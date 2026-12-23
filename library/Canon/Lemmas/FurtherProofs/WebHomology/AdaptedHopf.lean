/-
Complex functions of a link, adapted to an orbifold.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.RootChange
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Pullback
import Canon.Lemmas.FurtherProofs.Orbifold.Open
import Canon.Lemmas.FurtherProofs.WebHomology.AdaptedFunction
import Canon.Lemmas.FurtherProofs.WebHomology.HopfFunctions

/-!
# Hopf maps adapted to an orbifold

Two complex functions on a 3-manifold have a link as their zeros.  If the manifold is an orbifold
with the angle `π` along this link and along another web, then the functions can be changed near the
link, such that their square roots become smooth on the orbifold.

## Main results

* `FurtherProofs.WebHomology.IsBifold.contMDiffAt_proj`: off the vertices the projection of the
  orbifold of a web is smooth.
* `FurtherProofs.WebHomology.IsBifold.exists_isHopfSpace_of_le`: functions on an open set.
* `FurtherProofs.WebHomology.IsBifold.exists_isHopfSpace`: functions on the manifold.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Function
open TopologicalSpace (Opens)

noncomputable section

namespace FurtherProofs.WebHomology

open Orbifold Orbifold.OrbifoldSpace TightWeb

/-- A map is an immersion at a point if its composite with another map is one. -/
private theorem injective_mfderiv_of_comp {E E' E'' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*}
    [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {X Y Z : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [TopologicalSpace Y] [ChartedSpace H' Y] [TopologicalSpace Z]
    [ChartedSpace H'' Z] {f : X → Y} {g : Y → Z} {x : X} (hg : MDifferentiableAt I' I'' g (f x))
    (hf : MDifferentiableAt I I' f x) (h : Injective (mfderiv I I'' (g ∘ f) x)) :
    Injective (mfderiv I I' f x) := by
  rw [mfderiv_comp x hg hf] at h
  exact .of_comp h

variable {N : Type*} [TopologicalSpace N] [ChartedSpace Space N]

/-- Derivatives on an open set. -/
private theorem surjective_mfderiv_iff {O : Opens N} {k : N → ℂ} {x : O}
    (hk : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ k x) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun y : O => k y) x) ↔
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) k x) := by
  have hv := Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 3) (n := ∞) O x
  have h1 := mfderiv_comp x (hk.mdifferentiableAt (by simp)) (hv.mdifferentiableAt (by simp))
  have h2 := (hv.mfderivToContinuousLinearEquiv (by simp)).surjective
  rw [show (fun y : O => k y) = k ∘ Subtype.val from rfl, h1]
  exact ⟨fun h3 => .of_comp h3, fun h3 => h3.comp h2⟩

variable [OrbifoldSpace (𝓡 3) N] {K V : Set N}

/-- The projection to a manifold with a web is smooth off the vertices. -/
theorem IsBifold.contMDiffAt_proj (h : IsBifold K V) {y : Cover (𝓡 3) N} (hy : proj y ∉ V) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ proj y := by
  by_cases hK : proj y ∈ K
  · obtain ⟨f, b, rfl, hf, hb, h1⟩ := h.exists_edge ⟨hK, hy⟩
    have h2 : GaugeAnalysis.WebAtlas.sq 0 = 0 := by simp [GaugeAnalysis.WebAtlas.sq]
    have h3 : hf.localInverse (f 0) = 0 := hf.localInverse_left_inv hf.localInverse_mem_target
    have h4 := hf.localInverse_contMDiffAt
    have h5 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun z => b (GaugeAnalysis.WebAtlas.sq (hf.localInverse z)))
        (f 0) := by
      refine ContMDiffAt.comp (I' := 𝓡 3) _ (g := b) ?_
        (GaugeAnalysis.WebAtlas.contDiff_sq.contMDiff.contMDiffAt.comp _ h4)
      rw [h3, h2]
      exact hb.contMDiffAt
    refine h5.congr_of_eventuallyEq ?_
    have h6 := h4.continuousAt.eventually (by rwa [h3])
    filter_upwards [h6, hf.localInverse_eventuallyEq_right] with z h7 h8
    rw [← h7]
    exact congrArg proj h8.symm
  · exact (h.isLocalDiffeomorphAt hK).contMDiffAt

variable [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N] {O P : Opens N} {C : Set N}

/-- A complex function on the open set `O` is changed near its zeros `c`, so that its square root
becomes smooth on the orbifold over `P`. -/
private theorem IsBifold.exists_function (h : IsBifold K V) (hPO : P ≤ O) (hPV : ∀ x ∈ P, x ∉ V)
    {f : N → ℂ} (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ f O) {c d : Set N} (hc : IsCompact c)
    (hcP : c ⊆ P) (hfc : ∀ x ∈ O, f x = 0 ↔ x ∈ c)
    (hs : ∀ x ∈ c, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f x)) (hd : IsClosed d) (hcd : Disjoint c d)
    (hK : ∀ x ∈ P, x ∈ K ↔ x ∈ c ∨ x ∈ d) (hC : IsClosed C) (hcC : Disjoint c C) :
    ∃ g : N → ℂ, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ g O ∧ (∀ x ∈ C, g x = f x) ∧
      (∀ x ∈ O, g x = 0 ∧ f x = 0 ∨ 0 < ⟪g x, f x⟫) ∧
      (∀ x ∈ O, g x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) g x)) ∧
      ∀ y : Cover (𝓡 3) N, proj y ∈ P →
        ∃ (D : Set (Cover (𝓡 3) N)) (r : Cover (𝓡 3) N → ℂ), IsOpen D ∧ y ∈ D ∧
          ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ r D ∧ (∀ z ∈ D, r z ^ 2 = g (proj z)) ∧ ∀ z ∈ D,
            proj z ∉ d →
              Injective (mfderiv (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, ℂ)) (fun z => (proj z, r z)) z) := by
  have hcW : c ⊆ P \ (d ∪ C) :=
    fun x hx => ⟨hcP hx, fun h1 => h1.elim (disjoint_left.1 hcd hx) (disjoint_left.1 hcC hx)⟩
  obtain ⟨g, hg, hgf, hn, hgs, hr⟩ := h.exists_adapted O.isOpen hf hc (hcP.trans hPO) hfc hs
    (disjoint_left.2 fun x hx => hPV x (hcP hx)) (P.isOpen.sdiff (hd.union hC)) hcW
    (Subset.antisymm (fun x hx => ((hK x hx.2.1).1 hx.1).resolve_right fun h1 => hx.2.2 (.inl h1))
      fun x hx => ⟨(hK x (hcP hx)).2 (.inl hx), hcW hx⟩)
  have h0 (x) (hx : x ∈ O) (h1 : g x = 0) : x ∈ c :=
    (hn x hx).elim And.left fun h2 => absurd h2 (by simp [h1])
  refine ⟨g, hg, fun x hx => hgf x fun h2 => h2.2 (.inr hx), fun x hx =>
    (hn x hx).imp_left fun h1 => ⟨h1.2, (hfc x hx).2 h1.1⟩, fun x hx h1 => hgs x (h0 x hx h1),
    fun y hy => ?_⟩
  by_cases h1 : g (proj y) = 0
  · obtain ⟨D, r, hD, hyD, hr, h2, h3⟩ := hr y (h0 _ (hPO hy) h1)
    exact ⟨D, r, hD, hyD, hr, h2, fun z hz _ => h3 z hz⟩
  have hp : ∀ᶠ z in 𝓝 y, proj z ∈ P :=
    continuous_proj.continuousAt.eventually (P.isOpen.mem_nhds hy)
  have h2 (z) (hz : proj z ∈ P) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ proj z := h.contMDiffAt_proj (hPV _ hz)
  have h3 : ∀ᶠ z in 𝓝 y, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (g ∘ proj) z := hp.mono fun z hz =>
    (hg.contMDiffAt (O.isOpen.mem_nhds (hPO hz))).comp z (h2 z hz)
  obtain ⟨r, hr, -, hrg⟩ := exists_sqrt h3 h1
  obtain ⟨D, hD, hDo, hyD⟩ := eventually_nhds_iff.1
    (hp.and (hr.and (hrg.and (h3.self_of_nhds.continuousAt.eventually_ne h1))))
  refine ⟨D, r, hDo, hyD, fun z hz => (hD z hz).2.1.contMDiffWithinAt, fun z hz => (hD z hz).2.2.1,
    fun z hz h4 => ?_⟩
  obtain ⟨h5, h6, -, h7⟩ := hD z hz
  have h8 : proj z ∉ K := fun h8 => ((hK _ h5).1 h8).elim (fun h9 => h7 ((hn _ (hPO h5)).elim
    And.right fun h10 => absurd h10 (by simp [(hfc _ (hPO h5)).2 h9]))) h4
  exact injective_mfderiv_of_comp (g := Prod.fst) mdifferentiableAt_fst
    (((h2 z h5).prodMk h6).mdifferentiableAt (by simp))
    ((h.isLocalDiffeomorphAt h8).mfderivToContinuousLinearEquiv (by simp)).injective

/-- **Functions adapted to an orbifold.**  Two complex functions on the open set `O`, the zeros of
which lie in the open set `P`, are changed off the closed set `C`. -/
theorem IsBifold.exists_isHopfSpace_of_le (h : IsBifold K V) (hPO : P ≤ O) {f : N → ℂ × ℂ}
    (hf : IsHopfMap (𝓡 3) fun x : O => f x) (hc : IsCompact {x | x ∈ O ∧ (f x).1 = 0})
    (hd : IsCompact {x | x ∈ O ∧ (f x).2 = 0}) (hP : ∀ x ∈ O, (f x).1 = 0 ∨ (f x).2 = 0 → x ∈ P)
    (hPK : ∀ x ∈ P, x ∈ K ↔ (f x).1 = 0 ∨ (f x).2 = 0) (hPV : ∀ x ∈ P, x ∉ V) (hC : IsClosed C)
    (hCf : ∀ x ∈ C, x ∈ O → (f x).1 ≠ 0 ∧ (f x).2 ≠ 0) :
    ∃ g : N → ℂ × ℂ, IsHopfMap (𝓡 3) (fun x : O => g x) ∧ IsHopfSpace (𝓡 3) (fun x : P => g x) ∧
      (∀ x ∈ C, g x = f x) ∧
      ∀ x ∈ O, ((g x).1 = 0 ∧ (f x).1 = 0 ∨ 0 < ⟪(g x).1, (f x).1⟫) ∧
        ((g x).2 = 0 ∧ (f x).2 = 0 ∨ 0 < ⟪(g x).2, (f x).2⟫) := by
  have hfO : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ∞ f O := fun x hx =>
    (contMDiffAt_subtype_iff.1 (hf.contMDiff.contMDiffAt (x := ⟨x, hx⟩))).contMDiffWithinAt
  have hf1 : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun x => (f x).1) O :=
    contDiff_fst.contMDiff.comp_contMDiffOn hfO
  have hf2 : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun x => (f x).2) O :=
    contDiff_snd.contMDiff.comp_contMDiffOn hfO
  have hcd : Disjoint {x | x ∈ O ∧ (f x).1 = 0} {x | x ∈ O ∧ (f x).2 = 0} :=
    disjoint_left.2 fun x h1 h2 => hf.ne_zero ⟨x, h1.1⟩ (Prod.ext h1.2 h2.2)
  have hPK' (x) (hx : x ∈ P) : x ∈ K ↔ x ∈ {x | x ∈ O ∧ (f x).1 = 0} ∨
      x ∈ {x | x ∈ O ∧ (f x).2 = 0} :=
    (hPK x hx).trans (or_congr (and_iff_right (hPO hx)).symm (and_iff_right (hPO hx)).symm)
  obtain ⟨u, hu, hu1, hu2, hu3, hu4⟩ := h.exists_function hPO hPV hf1 hc
    (fun x hx => hP x hx.1 (.inl hx.2)) (fun x hx => (and_iff_right hx).symm)
    (fun x hx => (surjective_mfderiv_iff (x := ⟨x, hx.1⟩)
      (hf1.contMDiffAt (O.isOpen.mem_nhds hx.1))).1 (hf.surjective_fst hx.2))
    hd.isClosed hcd hPK' hC (disjoint_left.2 fun x hx h1 => (hCf x h1 hx.1).1 hx.2)
  obtain ⟨v, hv, hv1, hv2, hv3, hv4⟩ := h.exists_function hPO hPV hf2 hd
    (fun x hx => hP x hx.1 (.inr hx.2)) (fun x hx => (and_iff_right hx).symm)
    (fun x hx => (surjective_mfderiv_iff (x := ⟨x, hx.1⟩)
      (hf2.contMDiffAt (O.isOpen.mem_nhds hx.1))).1 (hf.surjective_snd hx.2))
    hc.isClosed hcd.symm (fun x hx => (hPK' x hx).trans or_comm) hC
    (disjoint_left.2 fun x hx h1 => (hCf x h1 hx.1).2 hx.2)
  have hp (y : Cover (𝓡 3) P) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ proj y.1 := h.contMDiffAt_proj (hPV _ y.2)
  have hp' : ContMDiff (𝓡 3) (𝓡 3) ∞ (proj : Cover (𝓡 3) P → P) :=
    (ContMDiff.subtypeVal_comp_iff _ _).1 fun y =>
      (hp y).comp y contMDiff_subtype_val.contMDiffAt
  have hO := contMDiff_subtype_val (I := 𝓡 3) (n := ∞) (U := O)
  refine ⟨fun x => (u x, v x), ⟨(hu.comp_contMDiff hO fun x => x.2).prodMk_space
    (hv.comp_contMDiff hO fun x => x.2), fun x h1 => hf.ne_zero x
      (Prod.ext ((eq_zero_iff (hu2 x x.2)).1 (congrArg Prod.fst h1))
        ((eq_zero_iff (hv2 x x.2)).1 (congrArg Prod.snd h1))), fun {x} h1 =>
      (surjective_mfderiv_iff (hu.contMDiffAt (O.isOpen.mem_nhds x.2))).2 (hu3 x x.2 h1),
      fun {x} h1 => (surjective_mfderiv_iff (hv.contMDiffAt (O.isOpen.mem_nhds x.2))).2
        (hv3 x x.2 h1)⟩, ⟨hp', fun {y} => ?_, fun y => ?_⟩,
    fun x hx => Prod.ext (hu1 x hx) (hv1 x hx), fun x hx => ⟨hu2 x hx, hv2 x hx⟩⟩
  · have h1 := hPK _ y.2
    rw [← eq_zero_iff (hu2 _ (hPO y.2)), ← eq_zero_iff (hv2 _ (hPO y.2))] at h1
    exact (h.mem_regular_iff y.1).trans (h1.not.trans not_or)
  obtain ⟨D, r, hD, hyD, hr, h1, h2⟩ := hu4 y.1 y.2
  obtain ⟨D', r', hD', hyD', hr', h1', h2'⟩ := hv4 y.1 y.2
  have hw := Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 3) (n := ∞) (coverOver (𝓡 3) P)
  have h3 (z : Cover (𝓡 3) N) (hz : z ∈ D ∩ D') :
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ∞ (fun z => (r z, r' z)) z :=
    (hr.contMDiffAt (hD.mem_nhds hz.1)).prodMk_space (hr'.contMDiffAt (hD'.mem_nhds hz.2))
  refine ⟨Subtype.val ⁻¹' (D ∩ D'), fun z => (r z.1, r' z.1), ⟨hyD, hyD'⟩,
    ⟨(hD.inter hD').preimage continuous_subtype_val, fun z hz =>
      ((h3 z.1 hz).comp z (hw z).contMDiffAt).contMDiffWithinAt, fun {z} hz =>
        Prod.ext (h1 z.1 hz.1) (h1' z.1 hz.2)⟩, fun z hz => ?_⟩
  have key (L : ℂ × ℂ →L[ℝ] ℂ) (h4 : Injective (mfderiv (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, ℂ))
      (fun z => (proj z, L (r z, r' z))) z.1)) : Injective (mfderiv (𝓡 3)
        ((𝓡 3).prod 𝓘(ℝ, ℂ × ℂ)) (fun z : Cover (𝓡 3) P => (proj z, r z.1, r' z.1)) z) := by
    have h5 := (hw z).mdifferentiableAt (by simp)
    refine injective_mfderiv_of_comp (g := fun p : P × ℂ × ℂ => ((p.1 : N), L p.2))
      (((contMDiff_subtype_val.comp contMDiff_fst).prodMk
        (L.contMDiff.comp contMDiff_snd)).mdifferentiable one_ne_zero _)
      ((hp' z).mdifferentiableAt (by simp) |>.prodMk
        (((h3 z.1 hz).mdifferentiableAt (by simp)).comp z h5)) ?_
    have h6 := mfderiv_comp (I := 𝓡 3) (I' := 𝓡 3) z (g := fun z => (proj z, L (r z, r' z)))
      (((hp z).prodMk (L.contMDiff.contMDiffAt.comp _ (h3 z.1 hz))).mdifferentiableAt (by simp)) h5
    exact h6 ▸ h4.comp ((hw z).mfderivToContinuousLinearEquiv (by simp)).injective
  by_cases h4 : (f (proj z.1)).2 = 0
  · exact key (.snd ℝ ℂ ℂ) (h2' z.1 hz.2 fun h5 => disjoint_left.1 hcd h5 ⟨h5.1, h4⟩)
  · exact key (.fst ℝ ℂ ℂ) (h2 z.1 hz.1 fun h5 => h4 h5.2)

/-- **Functions adapted to an orbifold.**  On the closed set `C` off the link they are the given
functions. -/
theorem IsBifold.exists_isHopfSpace (h : IsBifold K V) {f : N → ℂ × ℂ} (hf : IsHopfMap (𝓡 3) f)
    (hP : ∀ x, (f x).1 = 0 ∨ (f x).2 = 0 → x ∈ P)
    (hPK : ∀ x ∈ P, x ∈ K ↔ (f x).1 = 0 ∨ (f x).2 = 0) (hPV : ∀ x ∈ P, x ∉ V)
    (hC : IsClosed C) (hCf : ∀ x ∈ C, (f x).1 ≠ 0 ∧ (f x).2 ≠ 0) :
    ∃ ψ : N → ℂ × ℂ, IsHopfMap (𝓡 3) ψ ∧ IsHopfSpace (𝓡 3) (fun x : P => ψ x) ∧
      (∀ x ∈ C, ψ x = f x) ∧
      ∀ x, ((ψ x).1 = 0 ↔ (f x).1 = 0) ∧ ((ψ x).2 = 0 ↔ (f x).2 = 0) := by
  have hv := Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 3) (n := ∞) (⊤ : Opens N)
  have hc {k : N → ℂ} (hk : Continuous k) : IsCompact {x | x ∈ (⊤ : Opens N) ∧ k x = 0} := by
    convert (isClosed_singleton.preimage hk).isCompact using 1
    exact Set.ext fun x => and_iff_right trivial
  obtain ⟨g, hg, hg', hgC, hgf⟩ := h.exists_isHopfSpace_of_le (O := ⊤) le_top (hf.comp hv)
    (hc (continuous_fst.comp hf.contMDiff.continuous))
    (hc (continuous_snd.comp hf.contMDiff.continuous)) (fun x _ => hP x) hPK hPV hC
    fun x hx _ => hCf x hx
  refine ⟨g, hg.comp (j := fun x => ⟨x, mem_univ x⟩) fun x => ?_, hg', hgC, fun x =>
    ⟨eq_zero_iff (hgf x trivial).1, eq_zero_iff (hgf x trivial).2⟩⟩
  exact .of_comp_left (continuous_id.subtype_mk _).continuousAt (hv _)
    ((Diffeomorph.refl (𝓡 3) N ∞).isLocalDiffeomorph x)

end FurtherProofs.WebHomology
