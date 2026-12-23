/-
The closed manifold of a closure: the middle with a band of surfaces glued on.
-/
import Canon.Lemmas.GaugeAnalysis.Closure.SurfaceGenus
import Canon.Lemmas.Manifold.Orientation.UniformSign

/-!
# The seam of a closure

The middle of a closure has an end over each of the two surfaces.  A band `(-π / 2, π / 2) × S₊`
is glued to both: at `u < 0` to the end over `S₊` with the parameter `-u`, at `u > 0` to the end
over `S₋` with the parameter `u`, through a diffeomorphism `S₊ ≃ S₋`.  The level `u = 0` becomes
the surface of the closure.

## Main definitions

* `GaugeAnalysis.Closure.Seam B E E' h`: the glued manifold with its two charts.

## Main results

* `GaugeAnalysis.Closure.exists_seam`: it exists, oriented, for a suitable diffeomorphism.
-/

open Set Function Filter Topology Real
open scoped Manifold ContDiff
open Sutured (SuturedManifold)

noncomputable section

namespace GaugeAnalysis.Closure

attribute [local instance] Sutured.boundaryCharts Sutured.isManifold_boundaryCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {g : ℕ} {ε : ℝ} {P : Set M} {d : Discs g γ.numAnnuli}
  {K : BoundaryCollar M}

/-- The band `(-π / 2, π / 2) × S`. -/
def bandOpens (S : Type) [TopologicalSpace S] : TopologicalSpace.Opens (ℝ × S) :=
  ⟨Ioo (-(π / 2)) (π / 2) ×ˢ univ, isOpen_Ioo.prod isOpen_univ⟩

/-- Membership of the band. -/
theorem mem_bandOpens {S : Type} [TopologicalSpace S] {u : ℝ × S} :
    u ∈ bandOpens S ↔ u.1 ∈ Ioo (-(π / 2)) (π / 2) := by
  show u ∈ Ioo (-(π / 2)) (π / 2) ×ˢ univ ↔ _
  simp

/-- The middle with the band of surfaces glued on at both ends. -/
structure Seam (B : Bulk K γ d) (E : EndSurface γ 1 γ.rPlus d)
    (E' : EndSurface γ (-1) γ.rMinus d) (h : E.S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E'.S) where
  /-- The glued space. -/
  Y : Type
  /-- Its topology. -/
  [top : TopologicalSpace Y]
  /-- Its charts. -/
  [charted : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  /-- It is smooth. -/
  [manifold : IsManifold (𝓡 3) ∞ Y]
  /-- It is Hausdorff. -/
  [t2 : T2Space Y]
  /-- The middle in it. -/
  jW : B.W → Y
  /-- The band in it, of interest for `|u| < π / 2`. -/
  jS : ℝ × E.S → Y
  /-- Its orientation. -/
  orientation : Manifold.Orientation (𝓡 3) Y
  isOpenEmbedding_jW : IsOpenEmbedding jW
  isLocalDiffeomorph_jW : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ jW
  preserves_jW : B.orientation.Preserves orientation jW
  isLocalDiffeomorphAt_jS : ∀ u ∈ bandOpens E.S,
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ jS u
  injOn_jS : InjOn jS (bandOpens E.S)
  cover : ∀ y, (∃ w, jW w = y) ∨ ∃ x, jS (0, x) = y
  jS_neg : ∀ s ∈ Ioo 0 (π / 2), ∀ x, jS (-s, x) = jW (endMap B E (s, x))
  jS_pos : ∀ s ∈ Ioo 0 (π / 2), ∀ x, jS (s, x) = jW (endMap B E' (s, h x))
  jS_zero_ne : ∀ x w, jS (0, x) ≠ jW w

section SeamInstances

variable {B : Bulk K γ d} {E : EndSurface γ 1 γ.rPlus d} {E' : EndSurface γ (-1) γ.rMinus d}
  {h : E.S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E'.S}

/-- The topology of the glued manifold. -/
instance Seam.instTopologicalSpace (S : Seam B E E' h) : TopologicalSpace S.Y := S.top

/-- The charts of the glued manifold. -/
instance Seam.instChartedSpace (S : Seam B E E' h) :
    ChartedSpace (EuclideanSpace ℝ (Fin 3)) S.Y := S.charted

/-- The glued manifold is smooth. -/
instance Seam.instIsManifold (S : Seam B E E' h) : IsManifold (𝓡 3) ∞ S.Y := S.manifold

/-- The glued manifold is Hausdorff. -/
instance Seam.instT2Space (S : Seam B E E' h) : T2Space S.Y := S.t2

end SeamInstances

/-- A connected surface has an orientation that makes a map of a parameter interval times the
surface preserve orientation. -/
theorem exists_orientation_preservesAt {S W : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [PreconnectedSpace S]
    [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] [IsManifold (𝓡 3) ∞ W]
    (oS : Manifold.Orientation (𝓡 2) S) (oW : Manifold.Orientation (𝓡 3) W) {I : Set ℝ}
    (hI : IsPreconnected I) {f : ℝ × S → W}
    (hf : ∀ u ∈ I ×ˢ (univ : Set S), IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ f u) :
    ∃ oS' : Manifold.Orientation (𝓡 2) S, ∀ u ∈ I ×ˢ (univ : Set S),
      (Manifold.lineOrientation.prod oS').PreservesAt oW f u := by
  rcases (Manifold.lineOrientation.prod oS).forall_preservesAt_or_forall_neg oW (f := f)
    (n := ∞) (by simp) (hI.prod isPreconnected_univ) hf with h | h
  · exact ⟨oS, h⟩
  · refine ⟨-oS, fun u hu => ?_⟩
    rw [Manifold.Orientation.prod_neg]
    have := Manifold.Orientation.preservesAt_neg_neg_iff.2 (h u hu)
    rwa [Manifold.Orientation.neg_neg] at this

/-- **The seam exists**: for sides of one Euler characteristic there is a diffeomorphism of the
two surfaces, fixing a given point of the standard surface, along which the middle closes up to
an oriented manifold. -/
theorem exists_seam (B : Bulk K γ d) (E : EndSurface γ 1 γ.rPlus d)
    (E' : EndSurface γ (-1) γ.rMinus d)
    (hb : ∀ x ∈ (𝓡∂ 3).boundary M,
      (connectedComponentIn ((𝓡∂ 3).boundary M) x ∩ γ.annuli).Nonempty)
    (hχ : AlgebraicTopology.eulerCharacteristic γ.rPlus =
      AlgebraicTopology.eulerCharacteristic γ.rMinus) (q : Surface.standard g) :
    ∃ h : E.S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E'.S, h (E.kB q) = E'.kB q ∧ Nonempty (Seam B E E' h) := by
  classical
  have hP := γ.isSide_rPlus
  have hP' := γ.isSide_rMinus
  have := E.connectedSpace hP hb
  have := E'.connectedSpace hP' hb
  have := E.compactSpace hP
  -- both ends with the band's parameter
  let f : ℝ × E.S → B.W := fun u => endMap B E (-u.1, u.2)
  have hfd : ∀ u ∈ Ioo (-(π / 2)) 0 ×ˢ (univ : Set E.S),
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ f u := fun u hu =>
    (((ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).toDiffeomorph.isLocalDiffeomorph u.1).prodMap
      ((Diffeomorph.refl (𝓡 2) E.S ∞).isLocalDiffeomorph u.2)).comp _ _
      (isLocalDiffeomorphAt_endMap B E hP
        (show -u.1 ∈ Ioo 0 (π / 2) from ⟨by linarith [hu.1.2], by linarith [hu.1.1]⟩) u.2)
  obtain ⟨o₀⟩ := nonempty_orientation_endSurface E B hP
  obtain ⟨o₀'⟩ := nonempty_orientation_endSurface E' B hP'
  obtain ⟨o₁, ho₁⟩ := exists_orientation_preservesAt o₀ B.orientation isPreconnected_Ioo hfd
  obtain ⟨o₂, ho₂⟩ := exists_orientation_preservesAt o₀' B.orientation isPreconnected_Ioo
    (fun u (hu : u ∈ Ioo 0 (π / 2) ×ˢ (univ : Set E'.S)) =>
      isLocalDiffeomorphAt_endMap B E' hP' hu.1 u.2)
  obtain ⟨h, hhq, hho⟩ := exists_diffeomorph_endSurface B E E' hP hP' hb hχ q o₁ o₂
  refine ⟨h, hhq, ?_⟩
  let V : TopologicalSpace.Opens (ℝ × E.S) := bandOpens E.S
  let U : TopologicalSpace.Opens V :=
    ⟨{v | (v : ℝ × E.S).1 ≠ 0},
      isOpen_ne.preimage (continuous_fst.comp continuous_subtype_val)⟩
  let F : ℝ × E.S → B.W := fun u =>
    if u.1 < 0 then endMap B E (-u.1, u.2) else endMap B E' (u.1, h u.2)
  have hneg : ∀ x : U, ((x : V) : ℝ × E.S).1 < 0 →
      ((x : V) : ℝ × E.S) ∈ Ioo (-(π / 2)) 0 ×ˢ (univ : Set E.S) := fun x hx =>
    ⟨⟨(mem_bandOpens.1 (x : V).2).1, hx⟩, trivial⟩
  have hpos : ∀ x : U, ¬ ((x : V) : ℝ × E.S).1 < 0 →
      ((x : V) : ℝ × E.S).1 ∈ Ioo 0 (π / 2) := fun x hx =>
    ⟨lt_of_le_of_ne (not_lt.1 hx) (fun e => x.2 e.symm), (mem_bandOpens.1 (x : V).2).2⟩
  have hFneg : ∀ u : ℝ × E.S, u.1 < 0 → F =ᶠ[𝓝 u] f := fun u hu =>
    Eventually.mono ((isOpen_lt continuous_fst continuous_const).mem_nhds
      (show u ∈ {v : ℝ × E.S | v.1 < 0} from hu)) fun v hv => if_pos hv
  let f' : ℝ × E.S → B.W := endMap B E' ∘ Prod.map id h
  have hFpos : ∀ u : ℝ × E.S, 0 < u.1 → F =ᶠ[𝓝 u] f' := fun u hu =>
    Eventually.mono ((isOpen_lt continuous_const continuous_fst).mem_nhds
      (show u ∈ {v : ℝ × E.S | 0 < v.1} from hu)) fun v hv =>
        if_neg (not_lt.2 (show (0 : ℝ) < v.1 from hv).le)
  have hFd : ∀ x : U, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ F
      ((x : V) : ℝ × E.S) := by
    intro x
    by_cases hx : ((x : V) : ℝ × E.S).1 < 0
    · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hfd _ (hneg x hx))
        (hFneg _ hx).symm
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (f := f') ?_
        (hFpos _ (hpos x hx).1).symm
      exact (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph _).prodMap
        (h.isLocalDiffeomorph _)).comp _ _ (isLocalDiffeomorphAt_endMap B E' hP' (hpos x hx) _)
  have hFo : ∀ x : U, (Manifold.lineOrientation.prod o₁).PreservesAt B.orientation F
      ((x : V) : ℝ × E.S) := by
    intro x
    by_cases hx : ((x : V) : ℝ × E.S).1 < 0
    · exact (ho₁ _ (hneg x hx)).congr_of_eventuallyEq (hFneg _ hx).symm
    · refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq (f := f') ?_
        (hFpos _ (hpos x hx).1).symm
      refine Manifold.Orientation.PreservesAt.comp (ho₂ _ ⟨hpos x hx, trivial⟩)
        (Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_id _ _)
          (hho _) mdifferentiableAt_id (h.mdifferentiable (by simp) _)) ?_ ?_
      · exact (isLocalDiffeomorphAt_endMap B E' hP' (hpos x hx) _).contMDiffAt.mdifferentiableAt
          (by simp)
      · exact mdifferentiableAt_id.prodMap (h.mdifferentiable (by simp) _)
  let σ : U → B.W := fun x => F ((x : V) : ℝ × E.S)
  have hinj : Injective σ := by
    intro x y hxy
    refine Subtype.ext (Subtype.ext ?_)
    change F _ = F _ at hxy
    by_cases hx : ((x : V) : ℝ × E.S).1 < 0 <;> by_cases hy : ((y : V) : ℝ × E.S).1 < 0
    · rw [show F _ = f _ from if_pos hx, show F _ = f _ from if_pos hy] at hxy
      obtain ⟨h1, h2⟩ := Prod.mk.inj (injOn_endMap B E hP
        (x₁ := (-((x : V) : ℝ × E.S).1, _)) (x₂ := (-((y : V) : ℝ × E.S).1, _))
        ⟨⟨by linarith, by linarith [(hneg x hx).1.1]⟩, trivial⟩
        ⟨⟨by linarith, by linarith [(hneg y hy).1.1]⟩, trivial⟩ hxy)
      exact Prod.ext (neg_injective h1) h2
    · rw [show F _ = f _ from if_pos hx, show F _ = f' _ from if_neg hy] at hxy
      exact absurd hxy (endMap_ne_endMap B E E' hP hP' γ.disjoint_rPlus_rMinus
        ⟨by linarith, by linarith [(hneg x hx).1.1]⟩ (hpos y hy) _ _)
    · rw [show F _ = f' _ from if_neg hx, show F _ = f _ from if_pos hy] at hxy
      exact absurd hxy.symm (endMap_ne_endMap B E E' hP hP' γ.disjoint_rPlus_rMinus
        ⟨by linarith, by linarith [(hneg y hy).1.1]⟩ (hpos x hx) _ _)
    · rw [show F _ = f' _ from if_neg hx, show F _ = f' _ from if_neg hy] at hxy
      obtain ⟨h1, h2⟩ := Prod.mk.inj (injOn_endMap B E' hP'
        (x₁ := (((x : V) : ℝ × E.S).1, _)) (x₂ := (((y : V) : ℝ × E.S).1, _))
        ⟨hpos x hx, trivial⟩ ⟨hpos y hy, trivial⟩ hxy)
      exact Prod.ext h1 (h.injective h2)
  have hσ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ σ := fun x =>
    ((Manifold.isLocalDiffeomorph_subtype_val U x).comp _ _
      (Manifold.isLocalDiffeomorph_subtype_val V _)).comp _ _ (hFd x)
  have hsep : ∀ (a : B.W) (b : V), a ∉ range σ → b ∉ U →
      ∃ (P : Set B.W) (Q : Set V), IsOpen P ∧ IsOpen Q ∧ a ∈ P ∧ b ∈ Q ∧
        ∀ x : U, (x : V) ∈ Q → σ x ∉ P := by
    intro a b _ hb
    obtain ⟨P₁, hP₁, ha₁, δ₁, hδ₁, h₁⟩ := exists_nhds_endMap_notMem B E hP a
    obtain ⟨P₂, hP₂, ha₂, δ₂, hδ₂, h₂⟩ := exists_nhds_endMap_notMem B E' hP' a
    have hb0 : (b : ℝ × E.S).1 = 0 := not_not.1 hb
    refine ⟨P₁ ∩ P₂, {v | (v : ℝ × E.S).1 ∈ Ioo (-δ₁) δ₂}, hP₁.inter hP₂,
      isOpen_Ioo.preimage (continuous_fst.comp continuous_subtype_val), ⟨ha₁, ha₂⟩,
      show (b : ℝ × E.S).1 ∈ Ioo (-δ₁) δ₂ by rw [hb0]; constructor <;> linarith,
      fun x hx hxP => ?_⟩
    by_cases hn : ((x : V) : ℝ × E.S).1 < 0
    · refine h₁ (-((x : V) : ℝ × E.S).1) ⟨by linarith, by linarith [hx.1]⟩ ((x : V) : ℝ × E.S).2
        (by linarith [(hneg x hn).1.1]) ?_
      have := hxP.1
      rwa [show σ x = f _ from if_pos hn] at this
    · refine h₂ _ ⟨(hpos x hn).1, hx.2⟩ (h ((x : V) : ℝ × E.S).2) (hpos x hn).2 ?_
      have := hxP.2
      rwa [show σ x = f' _ from if_neg hn] at this
  obtain ⟨x₀⟩ : Nonempty E.S := inferInstance
  have : Nonempty V :=
    ⟨⟨(0, x₀), mem_bandOpens.2 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩⟩
  obtain ⟨Y, _, _, _, _, ja, jb, hja, hjb, hjad, hjbd, hcov, heq, hor⟩ :=
    exists_euclideanGluing (I := 𝓡 3) (J := 𝓘(ℝ, ℝ).prod (𝓡 2)) (n := 3) (by simp) (by simp)
      U σ hinj hσ hsep
  obtain ⟨oY, hoA, -⟩ := hor B.orientation ((Manifold.lineOrientation.prod o₁).restrictOpens V)
    (fun x => by
      refine Manifold.Orientation.PreservesAt.comp
        (f := fun y : U => ((y : V) : ℝ × E.S)) (hFo x) ?_
        ((hFd x).contMDiffAt.mdifferentiableAt (by simp))
        (((contMDiff_subtype_val (n := ∞)).comp contMDiff_subtype_val).mdifferentiableAt
          (by simp))
      exact ((Manifold.lineOrientation.prod o₁).restrictOpens_preserves V _).comp
        (((Manifold.lineOrientation.prod o₁).restrictOpens V).restrictOpens_preserves U x)
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)))
  have : Nonempty Y := ⟨jb (Classical.arbitrary V)⟩
  let jS : ℝ × E.S → Y := extend Subtype.val jb fun _ => Classical.arbitrary Y
  have hS : ∀ v, jS (v : V) = jb v := Subtype.val_injective.extend_apply _ _
  have hmid : ∀ x : E.S, ((0, x) : ℝ × E.S) ∈ bandOpens E.S := fun x =>
    mem_bandOpens.2 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hglue : ∀ (u : ℝ × E.S) (hu : u ∈ bandOpens E.S), u.1 ≠ 0 → jS u = ja (F u) :=
    fun u hu hu0 => (hS ⟨u, hu⟩).trans ((heq _ _).2 ⟨hu0, rfl⟩).symm
  exact ⟨{
    Y := Y
    jW := ja
    jS := jS
    orientation := oY
    isOpenEmbedding_jW := hja
    isLocalDiffeomorph_jW := hjad
    preserves_jW := hoA
    isLocalDiffeomorphAt_jS := fun u hu => Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (Manifold.isLocalDiffeomorph_subtype_val _ ⟨u, hu⟩) (hjbd ⟨u, hu⟩) (Eventually.of_forall hS)
    injOn_jS := fun u hu u' hu' e => congrArg Subtype.val
      (hjb.injective ((hS ⟨u, hu⟩).symm.trans (e.trans (hS ⟨u', hu'⟩))))
    cover := fun y => by
      rcases hcov.ge (mem_univ y) with ⟨a, rfl⟩ | ⟨⟨⟨u, x⟩, hu⟩, rfl⟩
      · exact Or.inl ⟨a, rfl⟩
      · rcases eq_or_ne u 0 with rfl | hu0
        · exact Or.inr ⟨x, hS ⟨(0, x), hu⟩⟩
        · exact Or.inl ⟨F (u, x), (hglue _ hu hu0).symm.trans (hS ⟨(u, x), hu⟩)⟩
    jS_neg := fun s hs x => by
      rw [hglue (-s, x) (mem_bandOpens.2 ⟨by linarith [hs.2], by linarith [hs.1, Real.pi_pos]⟩)
        (neg_ne_zero.2 hs.1.ne'), show F (-s, x) = f (-s, x) from if_pos (neg_neg_of_pos hs.1)]
      simp [f]
    jS_pos := fun s hs x => by
      rw [hglue (s, x) (mem_bandOpens.2 ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩) hs.1.ne',
        show F (s, x) = f' (s, x) from if_neg (not_lt.2 hs.1.le)]
      rfl
    jS_zero_ne := fun x w e => by
      obtain ⟨hU, -⟩ := (heq w ⟨(0, x), hmid x⟩).1 ((e.symm).trans (hS ⟨(0, x), hmid x⟩))
      exact hU rfl }⟩

end GaugeAnalysis.Closure
