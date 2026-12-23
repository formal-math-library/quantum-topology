/-
The closed surface on one side of the sutures of a closure.
-/
import Canon.Lemmas.GaugeAnalysis.Closure.Discs
import Canon.Lemmas.GaugeAnalysis.Closure.EuclideanGluing
import Canon.Lemmas.Sutured.BoundaryCoordinate
import Canon.Lemmas.Sutured.SideSurface

/-!
# The surface on one side

A side `P` of the sutures, at `1 ≤ ε t` in the collars, and the punctured standard surface are
glued along the insides of the discs, the radius `r` going to the height `ε cosh r`.  The result
is a closed surface, made of `P` and of the body of the standard surface.

## Main definitions

* `GaugeAnalysis.Closure.EndSurface γ ε P d`: the glued surface with its two charts.
* `GaugeAnalysis.Closure.EndSurface.ofSide`: the inclusion of the side.

## Main results

* `GaugeAnalysis.Closure.exists_endSurface`: it exists.
* `GaugeAnalysis.Closure.EndSurface.compactSpace`, `GaugeAnalysis.Closure.EndSurface.connectedSpace`: it
  is compact, and connected when every component of the boundary of `M` meets an annulus.
-/

open Set Function Filter Topology Real
open scoped Manifold ContDiff
open Sutured (SuturedManifold)

noncomputable section

namespace GaugeAnalysis.Closure

attribute [local instance] Sutured.boundaryCharts Sutured.isManifold_boundaryCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  (γ : SuturedManifold o) {g : ℕ}

/-- The height `ε cosh r` in the collar of the `i`-th annulus. -/
def join (ε : ℝ) (i : Fin γ.numAnnuli) (p : Circle × ℝ) : (𝓡∂ 3).boundary M :=
  γ.collarToBoundary i (p.1, ε * cosh p.2)

/-- The points of the boundary in a side and off the annuli. -/
def sideOpen (P : Set M) : Set ((𝓡∂ 3).boundary M) :=
  {y | (y : M) ∈ P ∧ (y : M) ∉ γ.annuli}

/-- The closed surface on the side `P`. -/
structure EndSurface (ε : ℝ) (P : Set M) (d : Discs g γ.numAnnuli) where
  /-- The surface. -/
  S : Type
  /-- Its topology. -/
  [top : TopologicalSpace S]
  /-- Its charts. -/
  [charted : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  /-- It is smooth. -/
  [manifold : IsManifold (𝓡 2) ∞ S]
  /-- It is Hausdorff. -/
  [t2 : T2Space S]
  /-- The chart from the boundary of `M`, of interest on the side off the annuli. -/
  kA : (𝓡∂ 3).boundary M → S
  /-- The chart from the standard surface, of interest off the centres. -/
  kB : Surface.standard g → S
  isLocalDiffeomorphAt_kA : ∀ y ∈ sideOpen γ P, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ kA y
  isLocalDiffeomorphAt_kB : ∀ q ∈ d.punctured, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ kB q
  injOn_kA : InjOn kA (sideOpen γ P)
  injOn_kB : InjOn kB d.punctured
  cover : ∀ x, (∃ y ∈ sideOpen γ P, kA y = x) ∨ ∃ q ∈ d.punctured, kB q = x
  eq_iff : ∀ y ∈ sideOpen γ P, ∀ q ∈ d.punctured, kA y = kB q ↔
    ∃ i p, p.2 ∈ Ioo (0 : ℝ) (1 / 2) ∧ q = d.band i p ∧ y = join γ ε i p

section EndSurfaceInstances

variable {γ} {ε : ℝ} {P : Set M} {d : Discs g γ.numAnnuli}

/-- The topology of the surface. -/
instance EndSurface.instTopologicalSpace (E : EndSurface γ ε P d) : TopologicalSpace E.S := E.top

/-- The charts of the surface. -/
instance EndSurface.instChartedSpace (E : EndSurface γ ε P d) :
    ChartedSpace (EuclideanSpace ℝ (Fin 2)) E.S := E.charted

/-- The surface is smooth. -/
instance EndSurface.instIsManifold (E : EndSurface γ ε P d) : IsManifold (𝓡 2) ∞ E.S := E.manifold

/-- The surface is Hausdorff. -/
instance EndSurface.instT2Space (E : EndSurface γ ε P d) : T2Space E.S := E.t2

end EndSurfaceInstances

variable {γ} {ε : ℝ} {P : Set M}

/-- The side off the annuli is open in the boundary. -/
theorem isOpen_sideOpen (hP : γ.IsSide ε P) : IsOpen (sideOpen γ P) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  have hA : γ.annuliᶜ ∈ 𝓝 (y : M) := γ.isClosed_annuli.isOpen_compl.mem_nhds hy.2
  have h := Filter.inter_mem (hP.mem_nhds_boundary _ hy.1 hy.2) (nhdsWithin_le_nhds hA)
  exact mem_of_superset (preimage_coe_mem_nhds_subtype.2 h) fun z hz => hz

/-- The height in the collar of a band point, times the side. -/
theorem one_le_mul_cosh (hε : ε * ε = 1) (r : ℝ) : 1 ≤ ε * (ε * cosh r) := by
  rw [← mul_assoc, hε, one_mul]
  exact Real.one_le_cosh r

/-- The band points off the rim join the side off the annuli. -/
theorem join_mem_sideOpen (hP : γ.IsSide ε P) (i : Fin γ.numAnnuli) {p : Circle × ℝ}
    (hp : p.2 ≠ 0) : join γ ε i p ∈ sideOpen γ P := by
  refine ⟨(hP.mem_iff i _).2 (one_le_mul_cosh hP.sq_eq_one _), fun h => ?_⟩
  obtain ⟨j, z, hjz⟩ :=
    hP.exists_eq_collar_of_mem_annuli ((hP.mem_iff i _).2 (one_le_mul_cosh hP.sq_eq_one _)) h
  obtain ⟨-, h2⟩ := γ.eq_of_collarToBoundary_eq
    (i := i) (j := j) (p := (p.1, ε * cosh p.2)) (q := (z, ε)) (Subtype.ext hjz)
  have h3 : ε * cosh p.2 = ε := (Prod.ext_iff.1 h2).2
  have hε : ε ≠ 0 := fun h0 => by simpa [h0] using hP.sq_eq_one
  exact absurd (mul_eq_left₀ hε |>.1 h3) (Real.one_lt_cosh.2 hp).ne'

/-- Band points at positive radius go to different boundary points. -/
theorem eq_of_join_eq (hP : γ.IsSide ε P) {i j : Fin γ.numAnnuli} {p q : Circle × ℝ}
    (hp : 0 ≤ p.2) (hq : 0 ≤ q.2) (h : join γ ε i p = join γ ε j q) : i = j ∧ p = q := by
  obtain ⟨hij, h2⟩ := γ.eq_of_collarToBoundary_eq h
  obtain ⟨h1, h3⟩ := Prod.ext_iff.1 h2
  have hε : ε ≠ 0 := fun h0 => by simpa [h0] using hP.sq_eq_one
  exact ⟨hij, Prod.ext h1 (cosh_injOn hp hq (mul_left_cancel₀ hε h3))⟩

/-- The join is a local diffeomorphism off the rim. -/
theorem isLocalDiffeomorphAt_join (hε : ε ≠ 0) (i : Fin γ.numAnnuli) {p : Circle × ℝ}
    (hp : p.2 ≠ 0) : IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ (join γ ε i) p := by
  let h : ℝ → ℝ := fun r => ε * cosh r
  have hd : HasFDerivAt h (ContinuousLinearMap.toSpanSingleton ℝ (ε * sinh p.2)) p.2 :=
    ((Real.hasDerivAt_cosh p.2).const_mul ε).hasFDerivAt
  have hb : Bijective (ContinuousLinearMap.toSpanSingleton ℝ (ε * sinh p.2)) := by
    have hne : ε * sinh p.2 ≠ 0 := mul_ne_zero hε (fun e => hp (Real.sinh_eq_zero.1 e))
    refine ⟨fun a b e => mul_right_cancel₀ hne (by simpa using e),
      fun b => ⟨b / (ε * sinh p.2), ?_⟩⟩
    rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, div_mul_cancel₀ _ hne]
  have hh := Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    (Eventually.of_forall fun r => (contDiff_const.mul Real.contDiff_cosh).contDiffAt) hd hb
  exact (((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph _).prodMap hh).comp _ _
    (γ.isLocalDiffeomorph_collarToBoundary i _)

variable (γ) in
/-- The surface on a side exists. -/
theorem exists_endSurface (hP : γ.IsSide ε P) (d : Discs g γ.numAnnuli) :
    Nonempty (EndSurface γ ε P d) := by
  classical
  have hε0 : ε ≠ 0 := fun h0 => by simpa [h0] using hP.sq_eq_one
  let A : TopologicalSpace.Opens ((𝓡∂ 3).boundary M) := ⟨sideOpen γ P, isOpen_sideOpen hP⟩
  let R : Set (Circle × ℝ) := {p | p.2 ∈ Ioo (0 : ℝ) (1 / 2)}
  have hRo : IsOpen R := isOpen_Ioo.preimage continuous_snd
  let U : TopologicalSpace.Opens d.punctured :=
    ⟨{b | (b : Surface.standard g) ∈ ⋃ i, d.band i '' R}, by
      refine (isOpen_iUnion fun i => ?_).preimage continuous_subtype_val
      rw [isOpen_iff_mem_nhds]
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨Φ, hΦ, he⟩ := d.isLocalDiffeomorphAt_band i hp.2
      rw [he hΦ]
      refine mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
        (hRo.inter Φ.open_source) inter_subset_right).mem_nhds ⟨p, ⟨hp, hΦ⟩, rfl⟩) ?_
      rintro _ ⟨x, ⟨hxS, hxΦ⟩, rfl⟩
      exact ⟨x, hxS, he hxΦ⟩⟩
  have hU : ∀ b : U, ∃ i p, p ∈ R ∧ d.band i p = (b : Surface.standard g) := fun b => by
    obtain ⟨i, p, hp, h⟩ := mem_iUnion.1 b.2
    exact ⟨i, p, hp, h⟩
  choose iU pU hpU hbU using hU
  let σ : U → A := fun b => ⟨join γ ε (iU b) (pU b), join_mem_sideOpen hP _ (hpU b).1.ne'⟩
  have hσ : ∀ (b : U) i p, p ∈ R → d.band i p = (b : Surface.standard g) →
      (σ b : (𝓡∂ 3).boundary M) = join γ ε i p := by
    intro b i p hp h
    obtain ⟨hi, hp'⟩ := d.band_eq (hpU b).2 hp.2 ((hbU b).trans h.symm)
    show join γ ε (iU b) (pU b) = _
    rw [hi, hp']
  have hinj : Injective σ := fun b b' h => by
    obtain ⟨hi, hp⟩ := eq_of_join_eq hP (hpU b).1.le (hpU b').1.le (congrArg Subtype.val h)
    refine Subtype.ext (Subtype.ext ((hbU b).symm.trans ?_))
    rw [hi, hp]
    exact hbU b'
  have hσd : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ σ := by
    intro b
    refine Manifold.isLocalDiffeomorphAt_of_comp_left (j := (Subtype.val : A → _))
      Subtype.val_injective (Manifold.isLocalDiffeomorph_subtype_val _ _) ?_
    let j : Circle × ℝ → U := fun p => if h : p ∈ R then
      ⟨⟨_, d.band_mem_punctured (iU b) h.2⟩, mem_iUnion.2 ⟨iU b, mem_image_of_mem _ h⟩⟩ else b
    have hj : ∀ p ∈ R, ((j p : d.punctured) : Surface.standard g) = d.band (iU b) p :=
      fun p hp => by simp [j, dif_pos hp]
    have hjb : j (pU b) = b := Subtype.ext (Subtype.ext ((hj _ (hpU b)).trans (hbU b)))
    rw [← hjb]
    refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq ?_
      (isLocalDiffeomorphAt_join hε0 (iU b) (hpU b).1.ne')
      ((hRo.eventually_mem (hpU b)).mono fun p hp => hσ _ _ p hp (hj p hp).symm)
    refine Manifold.isLocalDiffeomorphAt_of_comp_left
      (j := fun x : U => ((x : d.punctured) : Surface.standard g))
      (Subtype.val_injective.comp Subtype.val_injective)
      ((Manifold.isLocalDiffeomorph_subtype_val U _).comp _ _
        (Manifold.isLocalDiffeomorph_subtype_val _ _)) ?_
    exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (d.isLocalDiffeomorphAt_band _ (hpU b).2)
      ((hRo.eventually_mem (hpU b)).mono fun p hp => (hj p hp).symm)
  have hsep : ∀ (a : A) (b : d.punctured), a ∉ range σ → b ∉ U →
      ∃ (V : Set A) (Q : Set d.punctured), IsOpen V ∧ IsOpen Q ∧ a ∈ V ∧ b ∈ Q ∧
        ∀ x : U, (x : d.punctured) ∈ Q → σ x ∉ V := by
    intro a b _ hb
    have hbody : (b : Surface.standard g) ∈ d.body := by
      refine (d.mem_body_or_band b.2).resolve_right fun ⟨i, p, hp, h⟩ => hb ?_
      exact mem_iUnion.2 ⟨i, p, hp, h⟩
    let C : ℝ → Set ((𝓡∂ 3).boundary M) := fun δ => ⋃ i, join γ ε i '' (univ ×ˢ Icc 0 δ)
    have hC : ∀ δ, IsClosed (C δ) := fun δ => isClosed_iUnion_of_finite fun i =>
      ((isCompact_univ.prod isCompact_Icc).image ((γ.contMDiff_collarToBoundary i).continuous.comp
        (continuous_fst.prodMk (continuous_const.mul
          (Real.continuous_cosh.comp continuous_snd))))).isClosed
    obtain ⟨δ, hδ, hδa⟩ : ∃ δ > 0, (a : (𝓡∂ 3).boundary M) ∉ C δ := by
      by_cases h : ∃ i p, 0 ≤ p.2 ∧ join γ ε i p = a
      · obtain ⟨i, p, hp, hpa⟩ := h
        have hp0 : 0 < p.2 := lt_of_le_of_ne hp fun e => a.2.2 <| by
          rw [← hpa]
          refine mem_iUnion.2 ⟨i, (p.1, ε * cosh p.2), ?_, rfl⟩
          show ε * cosh p.2 ∈ Icc (-1 : ℝ) 1
          rw [← e, Real.cosh_zero, mul_one]
          exact hP.neg_one_le
        refine ⟨p.2 / 2, by linarith, fun hm => ?_⟩
        obtain ⟨j, q, hq, hqa⟩ := mem_iUnion.1 hm
        obtain ⟨-, rfl⟩ := eq_of_join_eq hP hq.2.1 hp (hqa.trans hpa.symm)
        linarith [hq.2.2]
      · exact ⟨1, one_pos, fun hm => by
          obtain ⟨j, q, hq, hqa⟩ := mem_iUnion.1 hm
          exact h ⟨j, q, hq.2.1, hqa⟩⟩
    refine ⟨Subtype.val ⁻¹' (C δ)ᶜ, Subtype.val ⁻¹' (d.inner δ)ᶜ,
      (hC δ).isOpen_compl.preimage continuous_subtype_val,
      (d.isClosed_inner δ).isOpen_compl.preimage continuous_subtype_val,
      hδa, d.notMem_inner hbody hδ, fun x hx hV => hV ?_⟩
    have hlt : (pU x).2 < δ := by
      refine d.lt_of_notMem_inner (hpU x).2 (i := iU x) ?_
      rw [hbU x]
      exact hx
    exact mem_iUnion.2 ⟨iU x, pU x, ⟨trivial, (hpU x).1.le, hlt.le⟩, rfl⟩
  have : Nonempty d.punctured := d.isConnected_punctured.nonempty.to_subtype
  obtain ⟨S, _, _, _, _, ja, jb, hja, hjb, hjad, hjbd, hcov, heq, -⟩ :=
    exists_euclideanGluing (I := 𝓡 2) (J := 𝓡 2) (n := 2) (by simp) (by simp) U σ hinj hσd hsep
  have : Nonempty S := ⟨jb (Classical.arbitrary _)⟩
  let kA : (𝓡∂ 3).boundary M → S := extend Subtype.val ja fun _ => Classical.arbitrary S
  let kB : Surface.standard g → S := extend Subtype.val jb fun _ => Classical.arbitrary S
  have hA : ∀ a, kA (a : A) = ja a := Subtype.val_injective.extend_apply _ _
  have hB : ∀ b, kB (b : d.punctured) = jb b := Subtype.val_injective.extend_apply _ _
  exact ⟨{
    S := S
    kA := kA
    kB := kB
    isLocalDiffeomorphAt_kA := fun y hy => Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (Manifold.isLocalDiffeomorph_subtype_val _ ⟨y, hy⟩) (hjad ⟨y, hy⟩) (Eventually.of_forall hA)
    isLocalDiffeomorphAt_kB := fun q hq => Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (Manifold.isLocalDiffeomorph_subtype_val _ ⟨q, hq⟩) (hjbd ⟨q, hq⟩) (Eventually.of_forall hB)
    injOn_kA := fun y hy y' hy' h => congrArg Subtype.val
      (hja.injective ((hA ⟨y, hy⟩).symm.trans (h.trans (hA ⟨y', hy'⟩))))
    injOn_kB := fun q hq q' hq' h => congrArg Subtype.val
      (hjb.injective ((hB ⟨q, hq⟩).symm.trans (h.trans (hB ⟨q', hq'⟩))))
    cover := fun x => by
      rcases hcov.ge (mem_univ x) with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact Or.inl ⟨a, a.2, hA a⟩
      · exact Or.inr ⟨b, b.2, hB b⟩
    eq_iff := fun y hy q hq => by
      refine Iff.trans ?_ ((heq ⟨y, hy⟩ ⟨q, hq⟩).trans ⟨?_, ?_⟩)
      · rw [← hA ⟨y, hy⟩, ← hB ⟨q, hq⟩]
      · rintro ⟨h, hy'⟩
        exact ⟨iU ⟨_, h⟩, pU ⟨_, h⟩, hpU _, (hbU ⟨_, h⟩).symm, (congrArg Subtype.val hy').symm⟩
      · rintro ⟨i, p, hp, hq', hy'⟩
        have h : (⟨q, hq⟩ : d.punctured) ∈ U := mem_iUnion.2 ⟨i, p, hp, hq'.symm⟩
        exact ⟨h, Subtype.ext ((hσ ⟨_, h⟩ i p hp hq'.symm).trans hy'.symm)⟩ }⟩

namespace EndSurface

variable {d : Discs g γ.numAnnuli} (E : EndSurface γ ε P d)

/-- The band and the join agree in the surface. -/
theorem kA_join (hP : γ.IsSide ε P) (i : Fin γ.numAnnuli) {p : Circle × ℝ}
    (hp : p.2 ∈ Ioo (0 : ℝ) (1 / 2)) : E.kA (join γ ε i p) = E.kB (d.band i p) :=
  (E.eq_iff _ (join_mem_sideOpen hP i hp.1.ne') _ (d.band_mem_punctured i hp.2)).2
    ⟨i, p, hp, rfl, rfl⟩

open Classical in
/-- The inclusion of the side: an edge goes to its rim. -/
def ofSide (y : (𝓡∂ 3).boundary M) : E.S :=
  if h : ∃ i z, γ.collarToBoundary i (z, ε) = y then
    E.kB (d.band h.choose (h.choose_spec.choose, 0))
  else E.kA y

/-- The value on an edge. -/
theorem ofSide_edge (i : Fin γ.numAnnuli) (z : Circle) :
    E.ofSide (γ.collarToBoundary i (z, ε)) = E.kB (d.band i (z, 0)) := by
  have h : ∃ j w, γ.collarToBoundary j (w, ε) = γ.collarToBoundary i (z, ε) := ⟨i, z, rfl⟩
  rw [ofSide, dif_pos h]
  obtain ⟨hj, hw⟩ := γ.eq_of_collarToBoundary_eq h.choose_spec.choose_spec
  rw [show h.choose_spec.choose = z from (Prod.ext_iff.1 hw).1, hj]

/-- The value off the annuli. -/
theorem ofSide_of_mem (hP : γ.IsSide ε P) {y : (𝓡∂ 3).boundary M} (hy : y ∈ sideOpen γ P) :
    E.ofSide y = E.kA y := by
  rw [ofSide, dif_neg]
  rintro ⟨i, z, rfl⟩
  exact hy.2 (mem_iUnion.2 ⟨i, (z, ε), hP.neg_one_le, rfl⟩)

/-- The part of the boundary in the side. -/
theorem mem_sideOpen_or_edge (hP : γ.IsSide ε P) {y : (𝓡∂ 3).boundary M} (hy : (y : M) ∈ P) :
    y ∈ sideOpen γ P ∨ ∃ i z, γ.collarToBoundary i (z, ε) = y := by
  by_cases h : (y : M) ∈ γ.annuli
  · obtain ⟨i, z, hiz⟩ := hP.exists_eq_collar_of_mem_annuli hy h
    exact Or.inr ⟨i, z, Subtype.ext hiz.symm⟩
  · exact Or.inl ⟨hy, h⟩

/-- Near an edge the inclusion of the side is the band. -/
theorem ofSide_collar (hP : γ.IsSide ε P) (i : Fin γ.numAnnuli) (z : Circle) {t : ℝ}
    (h1 : 1 ≤ ε * t) (h2 : ε * t < cosh (1 / 2)) :
    E.ofSide (γ.collarToBoundary i (z, t)) = E.kB (d.band i (z, arcosh (ε * t))) := by
  have ht : ε * (ε * t) = t := by rw [← mul_assoc, hP.sq_eq_one, one_mul]
  rcases eq_or_lt_of_le h1 with h | h
  · have ht' : t = ε := by rw [← ht, ← h, mul_one]
    rw [ht', E.ofSide_edge, hP.sq_eq_one, Real.arcosh_zero]
  · have hr : arcosh (ε * t) ∈ Ioo (0 : ℝ) (1 / 2) := by
      refine ⟨Real.arcosh_pos h, ?_⟩
      rw [← Real.arcosh_cosh (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
      exact (Real.arcosh_lt_arcosh (by linarith) (Real.cosh_pos _)).2 h2
    have hj : join γ ε i (z, arcosh (ε * t)) = γ.collarToBoundary i (z, t) := by
      rw [join, Real.cosh_arcosh h1, ht]
    rw [← hj, E.ofSide_of_mem hP (join_mem_sideOpen hP i hr.1.ne'), E.kA_join hP i hr]

/-- The inclusion of the side is continuous. -/
theorem continuousOn_ofSide (hP : γ.IsSide ε P) :
    ContinuousOn E.ofSide (Subtype.val ⁻¹' P) := by
  intro y hy
  rcases mem_sideOpen_or_edge hP hy with ho | ⟨i, z, rfl⟩
  · refine ContinuousAt.continuousWithinAt ?_
    refine (E.isLocalDiffeomorphAt_kA y ho).contMDiffAt.continuousAt.congr ?_
    filter_upwards [(isOpen_sideOpen hP).mem_nhds ho] with w hw
    exact (E.ofSide_of_mem hP hw).symm
  · let C := γ.collarToBoundary i
    have hC : IsOpenEmbedding C := IsOpenEmbedding.of_continuous_injective_isOpenMap
      (γ.contMDiff_collarToBoundary i).continuous (γ.injective_collarToBoundary i)
      (γ.isLocalDiffeomorph_collarToBoundary i).isOpenMap
    have hcont : ContinuousWithinAt (fun p : Circle × ℝ => E.ofSide (C p))
        (C ⁻¹' (Subtype.val ⁻¹' P)) (z, ε) := by
      have hf : ContinuousWithinAt (fun p : Circle × ℝ => d.band i (p.1, arcosh (ε * p.2)))
          (C ⁻¹' (Subtype.val ⁻¹' P)) (z, ε) := by
        refine (d.continuous_band i).continuousAt.comp_continuousWithinAt
          (continuousWithinAt_fst.prodMk ?_)
        refine ContinuousWithinAt.comp (g := arcosh) (f := fun p : Circle × ℝ => ε * p.2)
          (t := Ici 1) ?_ (continuous_const.mul continuous_snd).continuousWithinAt
          fun p hp => (hP.mem_iff i p).1 hp
        exact Real.continuousOn_arcosh _ (mem_Ici.2 hP.sq_eq_one.ge)
      have hval : d.band i (z, arcosh (ε * ε)) = d.band i (z, 0) := by
        rw [hP.sq_eq_one, Real.arcosh_zero]
      refine (((E.isLocalDiffeomorphAt_kB _ (d.band_mem_punctured i
        (p := (z, 0)) (by norm_num))).contMDiffAt.continuousAt).comp_continuousWithinAt_of_eq
          hf hval).congr_of_eventuallyEq ?_ ?_
      · have hopen : IsOpen {p : Circle × ℝ | ε * p.2 < cosh (1 / 2)} :=
          isOpen_lt (continuous_const.mul continuous_snd) continuous_const
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hopen.mem_nhds
          (show ε * ε < cosh (1 / 2) by rw [hP.sq_eq_one]; exact Real.one_lt_cosh.2 (by norm_num)))]
          with p hp hp'
        exact E.ofSide_collar hP i p.1 ((hP.mem_iff i p).1 hp) hp'
      · exact E.ofSide_collar hP i z hP.sq_eq_one.ge
          (by rw [hP.sq_eq_one]; exact Real.one_lt_cosh.2 (by norm_num))
    have hmap : 𝓝[Subtype.val ⁻¹' P] C (z, ε) = map C (𝓝[C ⁻¹' (Subtype.val ⁻¹' P)] (z, ε)) := by
      rw [hC.isEmbedding.map_nhdsWithin_eq, image_preimage_eq_inter_range,
        nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (hC.isOpen_range.mem_nhds ⟨_, rfl⟩))]
    show Tendsto E.ofSide (𝓝[Subtype.val ⁻¹' P] C (z, ε)) (𝓝 (E.ofSide (C (z, ε))))
    rw [hmap, tendsto_map'_iff]
    exact hcont

/-- The side is injective in the surface. -/
theorem injOn_ofSide (hP : γ.IsSide ε P) : InjOn E.ofSide (Subtype.val ⁻¹' P) := by
  intro y hy y' hy' h
  have mixed : ∀ y ∈ sideOpen γ P, ∀ i z, E.kA y ≠ E.kB (d.band i (z, 0)) := by
    intro y hy i z e
    obtain ⟨j, p, hp, hq, -⟩ :=
      (E.eq_iff y hy _ (d.band_mem_punctured i (p := (z, 0)) (by norm_num))).1 e
    obtain ⟨-, rfl⟩ := d.band_eq (p := (z, 0)) (by norm_num) hp.2 hq
    exact lt_irrefl _ hp.1
  rcases mem_sideOpen_or_edge hP hy with ho | ⟨i, z, rfl⟩ <;>
    rcases mem_sideOpen_or_edge hP hy' with ho' | ⟨j, w, rfl⟩
  · rw [E.ofSide_of_mem hP ho, E.ofSide_of_mem hP ho'] at h
    exact E.injOn_kA ho ho' h
  · rw [E.ofSide_of_mem hP ho, E.ofSide_edge] at h
    exact absurd h (mixed y ho j w)
  · rw [E.ofSide_of_mem hP ho', E.ofSide_edge] at h
    exact absurd h.symm (mixed y' ho' i z)
  · rw [E.ofSide_edge, E.ofSide_edge] at h
    obtain ⟨rfl, e⟩ := d.band_eq (by norm_num) (by norm_num)
      (E.injOn_kB (d.band_mem_punctured i (by norm_num))
        (d.band_mem_punctured j (by norm_num)) h)
    rw [show z = w from (Prod.ext_iff.1 e).1]

/-- The side and the body meet only in the edges. -/
theorem ofSide_eq_kB_iff (hP : γ.IsSide ε P) {y : (𝓡∂ 3).boundary M} (hy : (y : M) ∈ P)
    {q : Surface.standard g} (hq : q ∈ d.body) :
    E.ofSide y = E.kB q ↔ ∃ i z, γ.collarToBoundary i (z, ε) = y ∧ d.band i (z, 0) = q := by
  refine ⟨fun h => ?_, fun ⟨i, z, hy', hq'⟩ => by rw [← hy', ← hq', E.ofSide_edge]⟩
  rcases mem_sideOpen_or_edge hP hy with ho | ⟨i, z, rfl⟩
  · rw [E.ofSide_of_mem hP ho] at h
    obtain ⟨j, p, hp, rfl, -⟩ := (E.eq_iff y ho q (d.body_subset_punctured hq)).1 h
    exact absurd hq (d.band_notMem_body j hp)
  · rw [E.ofSide_edge] at h
    exact ⟨i, z, rfl, E.injOn_kB (d.band_mem_punctured i (by norm_num))
      (d.body_subset_punctured hq) h⟩

/-- The side and the body make up the surface. -/
theorem exists_ofSide_or_body (hP : γ.IsSide ε P) (x : E.S) :
    (∃ y : (𝓡∂ 3).boundary M, (y : M) ∈ P ∧ E.ofSide y = x) ∨ ∃ q ∈ d.body, E.kB q = x := by
  rcases E.cover x with ⟨y, hy, rfl⟩ | ⟨q, hq, rfl⟩
  · exact Or.inl ⟨y, hy.1, E.ofSide_of_mem hP hy⟩
  · rcases d.mem_body_or_band hq with hb | ⟨i, p, hp, rfl⟩
    · exact Or.inr ⟨q, hb, rfl⟩
    · refine Or.inl ⟨join γ ε i p, (join_mem_sideOpen hP i hp.1.ne').1, ?_⟩
      rw [E.ofSide_of_mem hP (join_mem_sideOpen hP i hp.1.ne'), E.kA_join hP i hp]

/-- The body is continuous in the surface. -/
theorem continuousOn_kB : ContinuousOn E.kB d.body := fun q hq =>
  (E.isLocalDiffeomorphAt_kB q (d.body_subset_punctured hq)).contMDiffAt.continuousAt.continuousWithinAt

/-- The surface is compact. -/
theorem compactSpace (hP : γ.IsSide ε P) : CompactSpace E.S := by
  have : CompactSpace ((𝓡∂ 3).boundary M) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := M) (n := ∞) (by simp)).isCompact
  refine ⟨?_⟩
  have h1 := ((hP.isClosed.preimage continuous_subtype_val).isCompact).image_of_continuousOn
    (E.continuousOn_ofSide hP)
  have h2 := d.isCompact_body.image_of_continuousOn E.continuousOn_kB
  convert h1.union h2
  refine (eq_univ_of_forall fun x => ?_).symm
  rcases E.exists_ofSide_or_body hP x with ⟨y, hy, h⟩ | ⟨q, hq, h⟩
  · exact Or.inl ⟨y, hy, h⟩
  · exact Or.inr ⟨q, hq, h⟩

/-- The surface is connected if every component of the boundary of `M` meets an annulus. -/
theorem connectedSpace (hP : γ.IsSide ε P) (hb : ∀ x ∈ (𝓡∂ 3).boundary M,
    (connectedComponentIn ((𝓡∂ 3).boundary M) x ∩ γ.annuli).Nonempty) :
    ConnectedSpace E.S := by
  have hQ : IsConnected (E.kB '' d.punctured) := d.isConnected_punctured.image _ fun q hq =>
    (E.isLocalDiffeomorphAt_kB q hq).contMDiffAt.continuousAt.continuousWithinAt
  refine connectedSpace_iff_univ.2 ?_
  obtain ⟨b, hbQ⟩ := hQ.nonempty
  refine ⟨⟨b, trivial⟩, isPreconnected_of_forall b fun x _ => ?_⟩
  rcases E.exists_ofSide_or_body hP x with ⟨y, hy, hyx⟩ | ⟨q, hq, hqx⟩
  swap
  · exact ⟨_, subset_univ _, hbQ, ⟨q, d.body_subset_punctured hq, hqx⟩, hQ.isPreconnected⟩
  obtain ⟨i, z, hK⟩ := hP.exists_collar_mem_connectedComponentIn hb hy
  let K : Set ((𝓡∂ 3).boundary M) := Subtype.val ⁻¹' connectedComponentIn P y
  have hKc : IsPreconnected K := by
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    rw [Subtype.image_preimage_coe,
      inter_eq_self_of_subset_right ((connectedComponentIn_subset _ _).trans hP.subset_boundary)]
    exact isPreconnected_connectedComponentIn
  have hKP : K ⊆ Subtype.val ⁻¹' P := preimage_mono (connectedComponentIn_subset P y)
  refine ⟨E.ofSide '' K ∪ E.kB '' d.punctured, subset_univ _, Or.inr hbQ,
    Or.inl ⟨y, mem_connectedComponentIn hy, hyx⟩, ?_⟩
  refine (hKc.image _ ((E.continuousOn_ofSide hP).mono hKP)).union
    (E.kB (d.band i (z, 0))) ⟨γ.collarToBoundary i (z, ε), hK, E.ofSide_edge i z⟩
    ⟨_, d.band_mem_punctured i (by norm_num), rfl⟩ hQ.isPreconnected

end EndSurface

end GaugeAnalysis.Closure
