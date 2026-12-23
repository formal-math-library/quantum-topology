/-
Pieces of a surface cut out along regular levels.
-/
import Canon.Lasagna.Filling
import Canon.Lemmas.Manifold.HalfSpaceLocalInverse
import Canon.Lemmas.Manifold.RegularCut
import Canon.Lemmas.Manifold.Orientation.Pullback

/-!
# Cutting surfaces

The part of a framed oriented surface in a closed set is again one, as soon as near each of its
points the set either contains the surface or is cut out on it by a function with nonzero
derivative along the surface, at a point off the boundary.  Orientation and framing are inherited.

## Main results

* `Lasagna.Surface.exists_cut`: the cut surface.
-/

open scoped Manifold ContDiff Topology
open Module Set Function Filter

noncomputable section

namespace Lasagna

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type u} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W]

/-- A basis of the orientation `x` goes under a linear equivalence to one of the transported
orientation. -/
private theorem orientation_map_congr {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V']
    [Module ℝ V'] (b : Basis (Fin 2) ℝ V) (A : V ≃ₗ[ℝ] V') (h : finrank ℝ V = 2)
    (h' : finrank ℝ V' = 2) (x : _root_.Orientation ℝ V (Fin (finrank ℝ V)))
    (hb : b.orientation = _root_.Orientation.reindex ℝ V (finCongr h) x) :
    (b.map A).orientation =
      _root_.Orientation.reindex ℝ V' (finCongr h') (_root_.Orientation.congr A x) := by
  rw [Basis.orientation_map, hb]
  induction x using Module.Ray.ind with
  | h f hf => rfl

/-- The surface `S` lies in the set `c` near the point `x`. -/
def Surface.LiesInAt (S : Surface I W) (c : Set W) (x : W) : Prop :=
  ∃ O ∈ 𝓝 x, S.carrier ∩ O ⊆ c

/-- The set `c` is cut out on the surface `S` near its point `x` by a regular inequality: `x` is
no boundary point, and a smooth function vanishing at `x` is nonnegative exactly on `c` and has
nonzero derivative along the surface. -/
def Surface.IsCutAt (S : Surface I W) (c : Set W) (x : W) : Prop :=
  x ∉ S.boundary ∧ ∃ (h : W → ℝ) (O : Set W), O ∈ 𝓝 x ∧ ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h O ∧ h x = 0 ∧
    (∀ y ∈ S.carrier ∩ O, y ∈ c ↔ 0 ≤ h y) ∧
    ∃ p ∈ S.frames, p.1.proj = x ∧
      (mfderiv I 𝓘(ℝ, ℝ) h p.1.proj p.1.2 ≠ 0 ∨ mfderiv I 𝓘(ℝ, ℝ) h p.2.proj p.2.2 ≠ 0)

/-- A surface leaves a set at a point at which it is cut out regularly on it. -/
theorem Surface.IsCutAt.not_liesInAt {S : Surface I W} {c : Set W} {x : W} (h : S.IsCutAt c x) :
    ¬ S.LiesInAt c x := by
  obtain ⟨hnb, g, O, hO, hg, hg0, hiff, p, hp, hpx, hne⟩ := h
  obtain ⟨X, _, _, _, _, _, oX, i, ν, hi, -, -, -, -, -, hcar, hb, hfr, -⟩ :=
    S.exists_parametrization'
  rw [hfr] at hp
  obtain ⟨q, bas, -, rfl⟩ := hp
  change i q = x at hpx
  subst hpx
  rintro ⟨O', hO', hsub⟩
  have hmin : IsLocalMin (g ∘ i) q := by
    filter_upwards [hi.continuous.continuousAt.preimage_mem_nhds hO,
      hi.continuous.continuousAt.preimage_mem_nhds hO'] with r hr hr'
    show g (i q) ≤ g (i r)
    rw [hg0]
    exact (hiff _ ⟨hcar ▸ mem_range_self r, hr⟩).1 (hsub ⟨hcar ▸ mem_range_self r, hr'⟩)
  have hint : (𝓡∂ 2).IsInteriorPoint q := by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    exact fun hq => hnb (hb ▸ mem_image_of_mem i hq)
  have h0 := Manifold.HalfSpace.mfderiv_eq_zero_of_isLocalExtr hint
    (((hg.contMDiffAt hO).comp q (hi q)).mdifferentiableAt (by simp)) (Or.inl hmin)
  have hd : ∀ w, mfderiv I 𝓘(ℝ, ℝ) g (i q) (mfderiv (𝓡∂ 2) I i q w) = 0 := fun w => by
    rw [← mfderiv_comp_apply q ((hg.contMDiffAt hO).mdifferentiableAt (by simp))
      ((hi q).mdifferentiableAt (by simp)), h0]
    rfl
  exact hne.elim (fun h => h (hd _)) (fun h => h (hd _))

/-- **Cutting a surface.**  The part of a surface in a closed set which near each of its points
contains the surface or is cut out regularly on it is a surface, with the inherited orientation
and framing; its new boundary consists of the points near which the surface leaves the set. -/
theorem Surface.exists_cut (S : Surface I W) {c : Set W} (hcl : IsClosed c)
    (hc : ∀ x ∈ S.carrier ∩ c, S.LiesInAt c x ∨ S.IsCutAt c x) :
    ∃ S' : Surface I W, S'.carrier = S.carrier ∩ c ∧
      S'.boundary = S.boundary ∩ c ∪ {x | x ∈ S.carrier ∩ c ∧ ¬ S.LiesInAt c x} ∧
      S'.frames = {p | p ∈ S.frames ∧ p.1.proj ∈ c} ∧
      S'.normal = {v | v ∈ S.normal ∧ v.proj ∈ c} := by
  obtain ⟨X, _, _, _, _, _, oX, i, ν, hi, hii, hid, hν, hνp, hνn, hcar, hb, hfr, hn⟩ :=
    S.exists_parametrization'
  set K : Set X := i ⁻¹' c
  have hemb : Topology.IsClosedEmbedding i := hi.continuous.isClosedEmbedding hii
  have hnh : ∀ q, K ∈ 𝓝 q ↔ S.LiesInAt c (i q) := fun q => by
    rw [hemb.isInducing.nhds_eq_comap, mem_comap]
    constructor
    · rintro ⟨O, hO, hOK⟩
      refine ⟨O, hO, ?_⟩
      rintro y ⟨hy, hyO⟩
      rw [hcar] at hy
      obtain ⟨r, rfl⟩ := hy
      exact hOK hyO
    · rintro ⟨O, hO, hOc⟩
      exact ⟨O, hO, fun r hr => hOc ⟨hcar ▸ mem_range_self r, hr⟩⟩
  have hmem : ∀ {q : X}, q ∈ K → i q ∈ S.carrier ∩ c := fun {q} hq =>
    ⟨hcar ▸ mem_range_self q, hq⟩
  have hK : ∀ q ∈ K, K ∈ 𝓝 q ∨ (𝓡∂ 2).IsInteriorPoint q ∧ ∃ (h : X → ℝ) (O : Set X), O ∈ 𝓝 q ∧
      ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h O ∧ h q = 0 ∧ mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) h q ≠ 0 ∧
      ∀ y ∈ O, y ∈ K ↔ 0 ≤ h y := by
    intro q hq
    rcases hc (i q) (hmem hq) with hl | ⟨hnb, h, O, hO, hh, h0, hiff, p, hp, hpx, hne⟩
    · exact Or.inl ((hnh q).2 hl)
    refine Or.inr ⟨?_, h ∘ i, i ⁻¹' O, hi.continuous.continuousAt.preimage_mem_nhds hO,
      hh.comp hi.contMDiffOn fun y hy => hy, h0, fun e => ?_,
      fun y hy => hiff (i y) ⟨hcar ▸ mem_range_self y, hy⟩⟩
    · rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
      exact fun hbq => hnb (hb ▸ mem_image_of_mem i hbq)
    · rw [hfr] at hp
      obtain ⟨q', bas, -, rfl⟩ := hp
      obtain rfl : q' = q := hii hpx
      have hd : ∀ w, mfderiv I 𝓘(ℝ, ℝ) h (i q') (mfderiv (𝓡∂ 2) I i q' w) = 0 := fun w => by
        rw [← mfderiv_comp_apply q' ((hh.contMDiffAt hO).mdifferentiableAt (by simp))
          ((hi q').mdifferentiableAt (by simp)), e]
        rfl
      exact hne.elim (fun h => h (hd _)) (fun h => h (hd _))
  obtain ⟨_, _, hval, hbij, hbd, -⟩ := Manifold.exists_manifold_cut hK
  have : CompactSpace K :=
    isCompact_iff_compactSpace.1 (hcl.preimage hi.continuous).isCompact
  have hder : ∀ (s : K) w, mfderiv (𝓡∂ 2) I (i ∘ Subtype.val) s w =
      mfderiv (𝓡∂ 2) I i s (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : K → X) s w) := fun s w =>
    mfderiv_comp_apply s ((hi _).mdifferentiableAt (by simp))
      ((hval s).mdifferentiableAt (by simp)) w
  refine ⟨{
    carrier := S.carrier ∩ c
    boundary := S.boundary ∩ c ∪ {x | x ∈ S.carrier ∩ c ∧ ¬ S.LiesInAt c x}
    frames := {p | p ∈ S.frames ∧ p.1.proj ∈ c}
    normal := {v | v ∈ S.normal ∧ v.proj ∈ c}
    exists_parametrization' := ⟨K, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, oX.comap Subtype.val (hval.of_le (by simp)) hbij, i ∘ Subtype.val,
      ν ∘ Subtype.val, hi.comp hval, hii.comp Subtype.val_injective, fun s a b h => ?_,
      hν.comp hval, fun s => hνp s, fun s w h => ?_, ?_, ?_, ?_, ?_⟩ }, rfl, rfl, rfl, rfl⟩
  · rw [hder, hder] at h
    exact (hbij s).1 (hid s h)
  · exact hνn s _ (h.trans (congrArg (fun v => (⟨i s, v⟩ : TangentBundle I W)) (hder s w)))
  · rw [range_comp, Subtype.range_coe_subtype, hcar]
    ext y
    constructor
    · rintro ⟨⟨q, rfl⟩, hy⟩
      exact ⟨q, hy, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨mem_range_self q, hq⟩
  · ext y
    constructor
    · rintro (⟨hy, hyc⟩ | ⟨⟨hy, hyc⟩, hl⟩)
      · rw [hb] at hy
        obtain ⟨q, hq, rfl⟩ := hy
        exact ⟨⟨q, hyc⟩, (hbd ⟨q, hyc⟩).2 (Or.inl hq), rfl⟩
      · rw [hcar] at hy
        obtain ⟨q, rfl⟩ := hy
        exact ⟨⟨q, hyc⟩, (hbd ⟨q, hyc⟩).2 (Or.inr fun h => hl ((hnh q).1 h)), rfl⟩
    · rintro ⟨s, hs, rfl⟩
      rcases (hbd s).1 hs with h | h
      · exact Or.inl ⟨hb ▸ mem_image_of_mem i h, s.2⟩
      · exact Or.inr ⟨hmem s.2, fun hl => h ((hnh _).2 hl)⟩
  · ext p
    constructor
    · rintro ⟨hp, hpc⟩
      rw [hfr] at hp
      obtain ⟨q, b, hbo, rfl⟩ := hp
      let A := LinearEquiv.ofBijective
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : K → X) ⟨q, hpc⟩).toLinearMap (hbij ⟨q, hpc⟩)
      refine ⟨⟨q, hpc⟩, b.map A.symm, ?_, ?_⟩
      · have h2 : finrank ℝ (TangentSpace (𝓡∂ 2) (⟨q, hpc⟩ : K)) = 2 :=
          finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)
        obtain ⟨y, hy⟩ := (_root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) (⟨q, hpc⟩ : K))
          (finCongr h2)).surjective (b.map A.symm).orientation
        have h3 := orientation_map_congr (b.map A.symm) A h2
          (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) y hy.symm
        rw [show (b.map A.symm).map A = b from Basis.eq_of_apply_eq fun k => by simp, hbo] at h3
        refine hy.symm.trans (congrArg (_root_.Orientation.reindex ℝ _ _) ?_)
        exact (Equiv.eq_symm_apply _).2 ((_root_.Orientation.reindex ℝ _ _).injective h3).symm
      · have e : ∀ k, mfderiv (𝓡∂ 2) I (i ∘ Subtype.val) (⟨q, hpc⟩ : K) (b.map A.symm k) =
            mfderiv (𝓡∂ 2) I i q (b k) := fun k => by
          rw [hder, Basis.map_apply]
          exact congrArg (mfderiv (𝓡∂ 2) I i q) (A.apply_symm_apply (b k))
        rw [e, e]
        rfl
    · rintro ⟨s, b, hbo, rfl⟩
      let A := LinearEquiv.ofBijective
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : K → X) s).toLinearMap (hbij s)
      refine ⟨?_, s.2⟩
      rw [hfr]
      refine ⟨s, b.map A, ?_, ?_⟩
      · rw [orientation_map_congr b A _
          (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) _ hbo]
        exact congrArg (_root_.Orientation.reindex ℝ _ _)
          ((_root_.Orientation.congr A).apply_symm_apply (oX.toFun s))
      · rw [hder, hder]
        rfl
  · rw [range_comp, Subtype.range_coe_subtype, hn]
    ext v
    constructor
    · rintro ⟨⟨q, rfl⟩, hv⟩
      refine ⟨q, ?_, rfl⟩
      show i q ∈ c
      rwa [← hνp q]
    · rintro ⟨q, hq, rfl⟩
      refine ⟨mem_range_self q, ?_⟩
      rw [hνp q]
      exact hq

end Lasagna

end
