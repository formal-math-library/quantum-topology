/-
Double covers of closures that are given by surfaces in the sutured manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.CircleMapCover
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.DualSurface
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.Crossings
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.SurfacePotential
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SameClass

/-!
# Curves with the same parity on the sutured manifold

A double cover of a closure that is trivial on its surface compares odd curves by their crossings
with a closed surface in the interior of the sutured manifold.  So odd curves with the same parity
there have the same values.  The parities may be those of curves in two other closures.

## Main results

* `InstantonKnot.exists_surface_of_forall_loop`: the surface.
* `InstantonKnot.exists_isCompact_comparing`: curves with the same values.
* `InstantonKnot.exists_isCompact_detecting`: the case of a curve that lies in the closure.
-/

open scoped Manifold ContDiff
open Set Topology Function Filter Sutured
open InstantonFloer.Admissible
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Double covers with the same values on circles have the same values on closed curves. -/
theorem HasSign.congr {Y : Type*} [TopologicalSpace Y] {ρ ρ' : PathTransport Y ℤˣ} {w : Set Y}
    {ε : ℤˣ} (hw : HasSign ρ w ε) (h : ∀ c : C(Circle, Y),
      ρ.toFun (FundamentalGroup.circleLoop c) = ρ'.toFun (FundamentalGroup.circleLoop c)) :
    HasSign ρ' w ε := by
  obtain ⟨n, c, hc, hd, hcw, rfl⟩ := hw
  exact ⟨n, c, hc, hd, hcw, Finset.prod_congr rfl fun k _ => (h _).symm⟩

/-- The double covers of two maps to the circle of one class have the same values on circles. -/
theorem toFun_circleLoop_eq {Y : Type*} [TopologicalSpace Y] {θ η : Y → ℂ} (hθ : Continuous θ)
    (h1 : ∀ y, ‖θ y‖ = 1) (h : SameClassOn univ θ η) {δ δ' : PathTransport Y ℤˣ}
    (hδ : ∀ (x y : Y) (p : Path x y) (φ : ℝ → ℝ), Continuous φ →
      (∀ t : unitInterval, θ (p t) = Complex.exp (2 * Real.pi * φ t * .I)) →
        δ.toFun p = (-1) ^ (⌊φ 1⌋ - ⌊φ 0⌋))
    (hδ' : ∀ (x y : Y) (p : Path x y) (φ : ℝ → ℝ), Continuous φ →
      (∀ t : unitInterval, η (p t) = Complex.exp (2 * Real.pi * φ t * .I)) →
        δ'.toFun p = (-1) ^ (⌊φ 1⌋ - ⌊φ 0⌋)) (c : C(Circle, Y)) :
    δ.toFun (FundamentalGroup.circleLoop c) = δ'.toFun (FundamentalGroup.circleLoop c) := by
  obtain ⟨f, hf, hη⟩ := h
  have hf := continuousOn_univ.1 hf
  have hc : Continuous fun t : ℝ => c (Circle.exp (2 * Real.pi * t)) := by fun_prop
  have hp : Periodic (fun t : ℝ => c (Circle.exp (2 * Real.pi * t))) 1 := fun t => by
    simp only [mul_add, mul_one, Circle.periodic_exp _]
  obtain ⟨n, α, hα, hα1, hαθ⟩ := PropertyP.exists_hasDegree (f := θ)
    (c := fun t : ℝ => c (Circle.exp (2 * Real.pi * t))) (hθ.comp hc) (fun t => h1 _) hp
  have h2 : α 1 = α 0 + n := by simpa using hα1 0
  have h3 : c (Circle.exp (2 * Real.pi * 1)) = c (Circle.exp (2 * Real.pi * 0)) := by simp
  rw [hδ _ _ _ α hα fun t => hαθ t, hδ' _ _ _
    (fun t => α t + (2 * Real.pi)⁻¹ * f (c (Circle.exp (2 * Real.pi * t))))
    (hα.add (continuous_const.mul (hf.comp hc))) fun t => ?_]
  · rw [h2, h3, add_right_comm, Int.floor_add_intCast, Int.floor_add_intCast, add_sub_cancel_left,
      add_sub_cancel_left]
  · refine (hη _ (mem_univ _)).trans ((congrArg (· * _) (hαθ t)).trans ?_)
    rw [← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    rfl

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {Y Y' Z : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {oY : Manifold.Orientation (𝓡 3) Y} [TopologicalSpace Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y'] [T2Space Y']
  {oY' : Manifold.Orientation (𝓡 3) Y'} [TopologicalSpace Z]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
  {oZ : Manifold.Orientation (𝓡 3) Z}

/-- The boundary of the sutured manifold lies in the surface and the product piece. -/
theorem mem_of_isBoundaryPoint (hγ : γ.IsBalanced) (D : γ.Closure oZ) {x : M}
    (hx : (𝓡∂ 3).IsBoundaryPoint x) : D.inclM x ∈ D.surface ∪ range D.inclT := by
  rcases γ.boundary_eq.subset hx with ((h | h) | h) | h
  · exact .inl (.inl ⟨x, h, rfl⟩)
  · exact .inl (D.top_eq_bottom.superset (.inl ⟨x, h, rfl⟩))
  · rw [GaugeAnalysis.Closure.tori_eq_empty_of_meets_annuli hγ.2.2] at h
    exact absurd h (notMem_empty x)
  · obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 h
    exact .inr ⟨(⟨t, Ioo_subset_Icc_self ht⟩, D.edge i z), D.glue i z _⟩

/-- The arcs of a curve over the interior of the sutured manifold, seen in another closure. -/
private theorem exists_arcs [Nonempty Z] (C : γ.Closure oY) (D : γ.Closure oZ) {θ : Y → ℂ}
    {w : Set Y} (hw : IsTransverseCurve (𝓡 3) θ w) :
    ∃ (n : ℕ) (W : Fin n → Set ℝ) (L : Fin n → ℝ → Z), (∀ k, IsOpen (W k)) ∧
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ (L k) (W k)) ∧
      ∀ (F : Type) [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
        [IsManifold (𝓡 2) ∞ F] (f : C^∞⟮𝓡 2, F; 𝓡∂ 3, M⟯), range f ⊆ (𝓡∂ 3).interior M →
        (∀ k, ∀ t ∈ W k, ∀ a, D.inclM (f a) = L k t → Surjective
          (Manifold.sumDeriv (𝓡 2) 𝓘(ℝ, ℝ) (𝓡 3) (D.inclM ∘ f) (L k) a t)) →
        CrossesTransversely (𝓡 3) (C.inclM ∘ f) w := by
  obtain ⟨Φ, hΦ⟩ := exists_transition C D
  obtain ⟨n, c, hc, hcd, hcw, hct⟩ := id hw
  have hl (k) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t => c k (Circle.exp t) :=
    (c k).contMDiff.comp contMDiff_circleExp
  have hM : IsOpen ((𝓡∂ 3).interior M) := (𝓡∂ 3).isOpen_interior (n := ∞) (by simp)
  refine ⟨n, fun k => (fun t => c k (Circle.exp t)) ⁻¹' (C.inclM '' (𝓡∂ 3).interior M),
    fun k => Φ ∘ fun t => c k (Circle.exp t),
    fun k => (isOpen_image_inclM C hM subset_rfl).preimage (hl k).continuous, ?_, ?_⟩
  · rintro k t ⟨x, hx, hxt⟩
    replace hxt : C.inclM x = c k (Circle.exp t) := hxt
    exact (ContMDiffAt.comp t (hxt ▸ (hΦ x hx).2.contMDiffAt) (hl k t)).contMDiffWithinAt
  · intro F _ _ _ f hf hft
    have hfM (a : F) : f a ∈ (𝓡∂ 3).interior M := hf (mem_range_self a)
    refine crossesTransversely_of_exists hw.isLocalCurve fun a ha => ?_
    rw [hcw] at ha
    obtain ⟨k, z, hz⟩ := mem_iUnion.1 ha
    rw [← Circle.exp_arg z] at hz
    have hd := (hl k).mdifferentiableAt (x := Complex.arg z) (by simp)
    refine ⟨fun t => c k (Circle.exp t), _, hz.symm, hd,
      .of_forall fun r => hcw ▸ mem_iUnion.2 ⟨k, _, rfl⟩,
      (surjective_sumDeriv_comp_iff (g := C.inclM ∘ f) (hΦ _ (hfM a)).2 hz.symm
        (mdifferentiableAt_inclM_comp C f (hfM a)) hd).1 ?_⟩
    have hΦf : Φ ∘ (C.inclM ∘ f) = D.inclM ∘ f := funext fun b => (hΦ _ (hfM b)).1
    rw [hΦf]
    refine hft k _ ⟨f a, hfM a, hz.symm⟩ a ?_
    rw [← (hΦ _ (hfM a)).1]
    exact congrArg Φ hz.symm

/-- Curves in two closures which agree near a surface cross it in the same way. -/
theorem crossesTransversely_of_eventually_iff [T2Space Z] (C : γ.Closure oY)
    (D : γ.Closure oZ) {θ : Y → ℂ} {w : Set Y} (hw : IsTransverseCurve (𝓡 3) θ w) {η : Z → ℂ}
    {κ : Set Z} (hκ : IsTransverseCurve (𝓡 3) η κ) {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
    {f : C^∞⟮𝓡 2, F; 𝓡∂ 3, M⟯} (hf : range f ⊆ (𝓡∂ 3).interior M)
    (hfw : CrossesTransversely (𝓡 3) (C.inclM ∘ f) w)
    (h : ∀ a, ∀ᶠ x in 𝓝 (f a), D.inclM x ∈ κ ↔ C.inclM x ∈ w) :
    CrossesTransversely (𝓡 3) (D.inclM ∘ f) κ := by
  have hfM (a : F) : f a ∈ (𝓡∂ 3).interior M := hf (mem_range_self a)
  refine crossesTransversely_of_exists hκ.isLocalCurve fun a ha => ?_
  obtain ⟨c, hc, -, hc0, hcw, -, hcv⟩ := exists_arc_of_isTransverseCurve hw
    (show C.inclM (f a) ∈ w from (h a).self_of_nhds.1 ha)
  have : Nonempty Z := ⟨D.inclM (f a)⟩
  obtain ⟨Φ, hΦ⟩ := exists_transition C D
  have hΦf : Φ ∘ (C.inclM ∘ f) = D.inclM ∘ f := funext fun b => (hΦ _ (hfM b)).1
  have hd := (hc 0).mdifferentiableAt (by simp)
  refine ⟨Φ ∘ c, 0, ?_, ?_, ?_, ?_⟩
  · exact ((congrArg Φ hc0).trans (hΦ _ (hfM a)).1).symm
  · exact MDifferentiableAt.comp 0 (hc0 ▸ (hΦ _ (hfM a)).2.mdifferentiableAt (by simp)) hd
  · have hM : IsOpen ((𝓡∂ 3).interior M) := (𝓡∂ 3).isOpen_interior (n := ∞) (by simp)
    obtain ⟨O, hOκ, hO, haO⟩ := eventually_nhds_iff.1 (h a)
    filter_upwards [hc.continuous.continuousAt.preimage_mem_nhds
      ((isOpen_image_inclM C (hO.inter hM) inter_subset_right).mem_nhds
        (hc0 ▸ ⟨f a, ⟨haO, hfM a⟩, rfl⟩))] with r ⟨x, hx, hxr⟩
    rw [comp_apply, ← hxr, (hΦ x hx.2).1, hOκ x hx.1, hxr]
    exact hcw (mem_range_self r)
  · rw [← hΦf]
    exact (surjective_sumDeriv_comp_iff (g := C.inclM ∘ f) (hΦ _ (hfM a)).2 hc0.symm
      (mdifferentiableAt_inclM_comp C f (hfM a)) hd).2
        (hfw ⟨c, hc⟩ (fun s => hcw (mem_range_self s)) (fun s => (hcv s).1) a 0 hc0.symm)

variable [T2Space Z] [CompactSpace Z]

/-- A double cover of a closure that is trivial on its surface, or its product with the double cover
dual to the surface, is trivial off the interior of the sutured manifold.  So for odd curves it is
given, up to one sign, by the crossings with a closed surface inside, which may be chosen transverse
to curves in two other closures. -/
theorem exists_surface_of_forall_loop (hγ : γ.IsBalanced) (C : γ.Closure oY) (C' : γ.Closure oY')
    (D : γ.Closure oZ) {w : Set Y} {w' : Set Y'} {w₀ : Set Z} (hw : MeetsOddly C.fibreSurface w)
    (hw' : MeetsOddly C'.fibreSurface w') (hw₀ : MeetsOddly D.fibreSurface w₀)
    (ρ : PathTransport Z ℤˣ) (hρ : ∀ c : C(Circle, Z), range c ⊆ D.surface →
      ρ.toFun (FundamentalGroup.circleLoop c) = 1) :
    ∃ (F : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) F)
      (_ : IsManifold (𝓡 2) ∞ F) (f : C^∞⟮𝓡 2, F; 𝓡∂ 3, M⟯) (s : ℤˣ), CompactSpace F ∧ T2Space F ∧
        range f ⊆ (𝓡∂ 3).interior M ∧ CrossesTransversely (𝓡 3) (C.inclM ∘ f) w ∧
        CrossesTransversely (𝓡 3) (C'.inclM ∘ f) w' ∧
        ∀ (θ : Z → ℂ) (κ : Set Z), IsCircleMap θ → SameClassOn univ D.dual θ →
          IsTransverseCurve (𝓡 3) θ κ → Odd (κ ∩ {z | θ z = 1}).ncard →
            CrossesTransversely (𝓡 3) (D.inclM ∘ f) κ → ∀ ε, HasSign ρ κ ε →
              ε = s * (-1) ^ ((D.inclM ∘ f) ⁻¹' κ).ncard := by
  obtain ⟨δ, hδ, hδ'⟩ := exists_pathTransport_of_isCircleMap (θ := D.dual)
    ⟨D.contMDiff_dual, D.norm_dual⟩
  have hδw : HasSign δ w₀ (-1) := by
    have h := hδ w₀ hw₀.1
    have hodd : Odd (w₀ ∩ {z | D.dual z = 1}).ncard := hw₀.2
    rwa [hodd.neg_one_pow] at h
  have hδ'' : ∀ (x y : Z) (p : Path x y) (φ : unitInterval → ℝ), Continuous φ →
      (∀ t, D.dual (p t) = Complex.exp (2 * Real.pi * φ t * .I)) →
        δ.toFun p = (-1) ^ (⌊φ 1⌋ - ⌊φ 0⌋) := fun x y p φ hφ h => by
    simpa using hδ' x y p (IccExtend zero_le_one φ) hφ.Icc_extend' fun t => by simpa using h t
  obtain ⟨ρ', hρ', s, hs⟩ : ∃ ρ', (ρ' = ρ ∨ ρ' = ρ.mul δ) ∧
      IsTrivialNear ρ' (D.surface ∪ range D.inclT) := by
    rcases isTrivialNear_surface hγ hδ'' hδw hρ with h | h
    exacts [⟨ρ, .inl rfl, h⟩, ⟨_, .inr rfl, h⟩]
  have := D.isOfType.compactSpace
  have := D.isOfType.connectedSpace
  have : Nonempty Z := ⟨D.inclT (⟨1, by norm_num⟩, Classical.arbitrary D.T)⟩
  have hK : IsClosed (D.surface ∪ range D.inclT) := by
    refine .union ?_ (isCompact_range D.inclT.continuous).isClosed
    rw [← show {z | D.dual z = 1} = D.surface from Set.ext D.dual_eq_one]
    exact isClosed_singleton.preimage D.contMDiff_dual.continuous
  obtain ⟨n, W, L, hW, hL, hCw⟩ := exists_arcs C D hw.1
  obtain ⟨n', W', L', hW', hL', hCw'⟩ := exists_arcs C' D hw'.1
  obtain ⟨F, _, _, _, g, hF, hF', -, hgK, hgt, hsign⟩ := exists_dualSurface ρ' hK hs
    (W := Sum.elim W W') (c := Sum.elim L L') (Sum.forall.2 ⟨hW, hW'⟩) (Sum.forall.2 ⟨hL, hL'⟩)
  have hgM : range g ⊆ D.inclM '' (𝓡∂ 3).interior M := by
    rintro _ ⟨a, rfl⟩
    have ha : g a ∉ D.surface ∪ range D.inclT := disjoint_left.1 hgK (mem_range_self a)
    obtain ⟨x, hx⟩ | h := D.cover.superset (mem_univ (g a))
    · rw [← hx] at ha ⊢
      refine ⟨x, by_contra fun h => ha (mem_of_isBoundaryPoint hγ D ?_), rfl⟩
      exact ((𝓡∂ 3).isInteriorPoint_or_isBoundaryPoint x).resolve_left h
    · exact absurd (.inr h) ha
  obtain ⟨f, hf, hfg⟩ := exists_lift D g hgM
  rw [← hfg] at hgt hsign
  have hsurf (θ : Z → ℂ) (κ : Set Z) (hκ : IsTransverseCurve (𝓡 3) θ κ)
      (hcr : CrossesTransversely (𝓡 3) (D.inclM ∘ f) κ) {ε : ℤˣ} (hε : HasSign ρ' κ ε) :
      ε = (-1) ^ ((D.inclM ∘ f) ⁻¹' κ).ncard := hε.unique (hsign θ κ hκ hcr)
  have h1 := hCw F f hf fun k t ht a ha => hgt (.inl k) t ht a ha
  have h2 := hCw' F f hf fun k t ht a ha => hgt (.inr k) t ht a ha
  rcases hρ' with rfl | rfl
  · exact ⟨F, inferInstance, inferInstance, inferInstance, f, 1, hF, hF', hf, h1, h2,
      fun θ κ _ _ hκ _ hcr ε hε => (hsurf θ κ hκ hcr hε).trans (one_mul _).symm⟩
  · refine ⟨F, inferInstance, inferInstance, inferInstance, f, -1, hF, hF', hf, h1, h2,
      fun θ κ hθ hθD hκ hodd hcr ε hε => ?_⟩
    obtain ⟨η, hη, hη'⟩ := exists_pathTransport_of_isCircleMap hθ
    have hδκ : HasSign δ κ (-1) := by
      have h := hη κ hκ
      rw [hodd.neg_one_pow] at h
      exact h.congr fun c => (toFun_circleLoop_eq D.contMDiff_dual.continuous D.norm_dual hθD hδ'
        hη' c).symm
    rw [← hsurf θ κ hκ hcr (hε.mul hδκ), mul_comm ε, ← mul_assoc, Int.units_mul_self, one_mul]

/-- One double cover that is trivial on the surface of the closure does not tell curves with the
same parity on the sutured manifold apart. -/
private theorem exists_isCompact_of_forall_loop (hγ : γ.IsBalanced) (C : γ.Closure oY)
    (C' : γ.Closure oY') (D : γ.Closure oZ) {w : Set Y} {w' : Set Y'} {w₀ : Set Z}
    (hw : MeetsOddly C.fibreSurface w) (hw' : MeetsOddly C'.fibreSurface w')
    (hw₀ : MeetsOddly D.fibreSurface w₀)
    (h : MeetSurfacesWithSameParity (𝓡∂ 3) (𝓡 3) (𝓡 3) C.inclM w C'.inclM w')
    (ρ : PathTransport Z ℤˣ) (hρ : ∀ c : C(Circle, Z), range c ⊆ D.surface →
      ρ.toFun (FundamentalGroup.circleLoop c) = 1) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ (𝓡∂ 3).interior M ∧ ∀ (θ θ' : Z → ℂ) (κ κ' : Set Z),
      IsCircleMap θ → SameClassOn univ D.dual θ → IsTransverseCurve (𝓡 3) θ κ →
      Odd (κ ∩ {z | θ z = 1}).ncard →
      IsCircleMap θ' → SameClassOn univ D.dual θ' → IsTransverseCurve (𝓡 3) θ' κ' →
      Odd (κ' ∩ {z | θ' z = 1}).ncard →
      (∀ x ∈ K, (D.inclM x ∈ κ ↔ C.inclM x ∈ w) ∧ (D.inclM x ∈ κ' ↔ C'.inclM x ∈ w')) →
      ∀ ε, HasSign ρ κ ε → HasSign ρ κ' ε := by
  obtain ⟨F, _, _, _, f, s, hF, hF', hf, hfw, hfw', hsign⟩ :=
    exists_surface_of_forall_loop hγ C C' D hw hw' hw₀ ρ hρ
  obtain ⟨K, hK, hfK, hKM⟩ := exists_compact_between (isCompact_range f.contMDiff.continuous)
    ((𝓡∂ 3).isOpen_interior (n := ∞) (by simp)) hf
  refine ⟨K, hK, hKM, fun θ θ' κ κ' hθ hθD hκ hodd hθ' hθD' hκ' hodd' hO ε hε => ?_⟩
  have hfO (a : F) : ∀ᶠ x in 𝓝 (f a), x ∈ K := mem_interior_iff_mem_nhds.1 (hfK ⟨a, rfl⟩)
  obtain ⟨ε', hε'⟩ := exists_hasSign hκ' ρ
  have h1 := hsign θ κ hθ hθD hκ hodd (crossesTransversely_of_eventually_iff C D hw.1 hκ hf hfw
    fun a => (hfO a).mono fun x hx => (hO x hx).1) ε hε
  have h2 := hsign θ' κ' hθ' hθD' hκ' hodd' (crossesTransversely_of_eventually_iff C' D hw'.1 hκ' hf
    hfw' fun a => (hfO a).mono fun x hx => (hO x hx).2) ε' hε'
  have h3 : (D.inclM ∘ f) ⁻¹' κ = (C.inclM ∘ f) ⁻¹' w :=
    ext fun a => (hO _ (hfO a).self_of_nhds).1
  have h4 : (D.inclM ∘ f) ⁻¹' κ' = (C'.inclM ∘ f) ⁻¹' w' :=
    ext fun a => (hO _ (hfO a).self_of_nhds).2
  rw [h3, neg_one_pow_congr (Nat.even_add.1 (h.even f hf hfw hfw')), ← h4, ← h2] at h1
  rwa [h1]

/-- **Curves with the same parity on the sutured manifold** have the same values for all double
covers that are trivial on the surface of a closure, also if the parities are those of curves in two
other closures.  For this it is enough that they agree with these curves on a compact part of the
interior. -/
theorem exists_isCompact_comparing (hγ : γ.IsBalanced) (C : γ.Closure oY) (C' : γ.Closure oY')
    (D : γ.Closure oZ) {w : Set Y} {w' : Set Y'} (hw : MeetsOddly C.fibreSurface w)
    (hw' : MeetsOddly C'.fibreSurface w')
    (h : MeetSurfacesWithSameParity (𝓡∂ 3) (𝓡 3) (𝓡 3) C.inclM w C'.inclM w') {w₀ : Set Z}
    (hw₀ : MeetsOddly D.fibreSurface w₀) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ (𝓡∂ 3).interior M ∧ ∀ (θ θ' : Z → ℂ) (κ κ' : Set Z),
      IsCircleMap θ → SameClassOn univ D.dual θ → IsTransverseCurve (𝓡 3) θ κ →
      Odd (κ ∩ {z | θ z = 1}).ncard →
      IsCircleMap θ' → SameClassOn univ D.dual θ' → IsTransverseCurve (𝓡 3) θ' κ' →
      Odd (κ' ∩ {z | θ' z = 1}).ncard →
      (∀ x ∈ K, (D.inclM x ∈ κ ↔ C.inclM x ∈ w) ∧ (D.inclM x ∈ κ' ↔ C'.inclM x ∈ w')) →
      ∀ ρ : PathTransport Z ℤˣ, (∀ c : C(Circle, Z), range c ⊆ D.surface →
        ρ.toFun (FundamentalGroup.circleLoop c) = 1) → ∀ ε, HasSign ρ κ ε → HasSign ρ κ' ε := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Z
  obtain ⟨s, hs, hs'⟩ := PathTransport.exists_finite_forall_exists_eq_gauge (G := ℤˣ)
    (ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 3)) Z)
  have key (σ : PathTransport Z ℤˣ) : ∃ K : Set M, IsCompact K ∧ K ⊆ (𝓡∂ 3).interior M ∧
      ((∀ c : C(Circle, Z), range c ⊆ D.surface →
        σ.toFun (FundamentalGroup.circleLoop c) = 1) → ∀ (θ θ' : Z → ℂ) (κ κ' : Set Z),
      IsCircleMap θ → SameClassOn univ D.dual θ → IsTransverseCurve (𝓡 3) θ κ →
      Odd (κ ∩ {z | θ z = 1}).ncard →
      IsCircleMap θ' → SameClassOn univ D.dual θ' → IsTransverseCurve (𝓡 3) θ' κ' →
      Odd (κ' ∩ {z | θ' z = 1}).ncard →
      (∀ x ∈ K, (D.inclM x ∈ κ ↔ C.inclM x ∈ w) ∧ (D.inclM x ∈ κ' ↔ C'.inclM x ∈ w')) →
      ∀ ε, HasSign σ κ ε → HasSign σ κ' ε) := by
    by_cases hσ : ∀ c : C(Circle, Z), range c ⊆ D.surface →
      σ.toFun (FundamentalGroup.circleLoop c) = 1
    · obtain ⟨K, hK, hKM, hKσ⟩ := exists_isCompact_of_forall_loop hγ C C' D hw hw' hw₀ h σ hσ
      exact ⟨K, hK, hKM, fun _ => hKσ⟩
    · exact ⟨∅, isCompact_empty, empty_subset _, fun h => absurd h hσ⟩
  choose K hK hKM hKσ using key
  refine ⟨⋃ σ ∈ s, K σ, hs.isCompact_biUnion fun σ _ => hK σ, iUnion₂_subset fun σ _ => hKM σ,
    fun θ θ' κ κ' hθ hθD hκ hodd hθ' hθD' hκ' hodd' hO ρ hρ ε hε => ?_⟩
  obtain ⟨σ, hσ, g, rfl⟩ := hs' ρ
  have hg (c : C(Circle, Z)) : (σ.gauge g).toFun (FundamentalGroup.circleLoop c) =
      σ.toFun (FundamentalGroup.circleLoop c) := by
    rw [PathTransport.gauge_toFun, mul_right_comm, inv_mul_cancel, one_mul]
  exact (hKσ σ (fun c hc => (hg c).symm.trans (hρ c hc)) θ θ' κ κ' hθ hθD hκ hodd hθ' hθD' hκ' hodd'
    (fun x hx => hO x (mem_biUnion hσ hx)) ε (hε.congr hg)).congr fun c => (hg c).symm

/-- The case of a curve in the same closure. -/
theorem exists_isCompact_detecting (hγ : γ.IsBalanced) (C : γ.Closure oY) (D : γ.Closure oZ)
    {w : Set Y} {w' : Set Z} (hw : MeetsOddly C.fibreSurface w) (hw' : MeetsOddly D.fibreSurface w')
    (h : MeetSurfacesWithSameParity (𝓡∂ 3) (𝓡 3) (𝓡 3) C.inclM w D.inclM w') :
    ∃ K : Set M, IsCompact K ∧ K ⊆ (𝓡∂ 3).interior M ∧ ∀ (θ : Z → ℂ) (κ : Set Z),
      IsCircleMap θ → SameClassOn univ D.dual θ → IsTransverseCurve (𝓡 3) θ κ →
      Odd (κ ∩ {z | θ z = 1}).ncard →
      (∃ O, IsOpen O ∧ K ⊆ O ∧ ∀ x ∈ O, D.inclM x ∈ κ ↔ C.inclM x ∈ w) →
      ∀ ρ : PathTransport Z ℤˣ, (∀ c : C(Circle, Z), range c ⊆ D.surface →
        ρ.toFun (FundamentalGroup.circleLoop c) = 1) → ∀ ε, HasSign ρ κ ε → HasSign ρ w' ε := by
  obtain ⟨K, hK, hKM, h⟩ := exists_isCompact_comparing hγ C D D hw hw' h hw'
  exact ⟨K, hK, hKM, fun θ κ hθ hθD hκ hodd ⟨O, _, hKO, hO⟩ =>
    h θ D.dual κ w' hθ hθD hκ hodd ⟨D.contMDiff_dual, D.norm_dual⟩ (.refl _ _) hw'.1 hw'.2
      fun x hx => ⟨hO x (hKO hx), Iff.rfl⟩⟩

end FurtherProofs.InstantonKnot
