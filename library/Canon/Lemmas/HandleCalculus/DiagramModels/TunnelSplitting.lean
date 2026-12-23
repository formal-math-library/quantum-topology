/-
A Heegaard splitting of genus three of the boundary of the model with one handle.
-/
import Canon.Lemmas.HandleCalculus.DiagramModels.TunnelMaps
import Canon.Lemmas.HandleCalculus.Model.Halves
import Canon.Lemmas.Manifold3.SmoothHandlebodyModel

/-!
# The splitting by two tunnels

The boundary of the model with one handle is the double of a square solid torus.  The upper copy
without two vertical tunnels is a handlebody of genus three, and so is the lower copy with the
two tunnels: it is the solid torus with two arches.  A disc in the upper copy that misses the
tunnels has a mirror disc in the second piece, and the middle cross-sections of the tunnels are
discs of it too.

## Main definitions and results

* `HandleCalculus.DiagramModels.BoundsDiscIn`: a set bounds a disc in one piece of a splitting.
* `HandleCalculus.DiagramModels.BoundsDiscIn.exists_param`: the disc fits any parametrisation.
* `HandleCalculus.DiagramModels.exists_tunnelSplitting`: the splitting and its discs.
-/

open Set Metric Filter Topology Manifold3
open scoped Real

noncomputable section

namespace HandleCalculus.DiagramModels

/-- The set `C` bounds a disc in `H` that meets `H'` only along it. -/
def BoundsDiscIn {M : Type*} [TopologicalSpace M] (H H' C : Set M) : Prop :=
  ∃ F : closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ H ∧
    (∀ z : closedBall (0 : ℂ) 1, F z ∈ H' ↔ ‖(z : ℂ)‖ = 1) ∧ F '' {z | ‖(z : ℂ)‖ = 1} = C

/-- A disc with a given boundary fits any parametrisation of that boundary. -/
theorem BoundsDiscIn.exists_param {M : Type*} [TopologicalSpace M] [T2Space M] {H H' C : Set M}
    (h : BoundsDiscIn H H' C) {α : Circle → M} (hα : IsEmbedding α) (hC : range α = C) :
    ∃ F : closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ H ∧
      (∀ z : closedBall (0 : ℂ) 1, F z ∈ H' ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = α u := by
  obtain ⟨F, hF, hFH, hFH', hFC⟩ := h
  let i : Circle → closedBall (0 : ℂ) 1 := fun u =>
    ⟨(u : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  have hβ : ∀ u, ∃ v : Circle, F (i v) = α u := fun u => by
    obtain ⟨z, hz, hzu⟩ := hFC.symm.subset (hC.subset (mem_range_self u))
    exact ⟨⟨(z : ℂ), mem_sphere_zero_iff_norm.2 hz⟩, hzu⟩
  choose β hβ using hβ
  have hβc : Continuous β := by
    have : Continuous fun u => F (i (β u)) := by simpa only [hβ] using hα.continuous
    refine Topology.IsInducing.continuous_iff (g := fun v : Circle => F (i v))
      (IsEmbedding.isInducing ?_) |>.2 this
    refine ((hF.continuous.comp hi).isClosedEmbedding fun u v huv => ?_).isEmbedding
    exact Subtype.ext (congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ)) (hF.injective huv))
  have hβi : Function.Injective β := fun u v huv => hα.injective (by rw [← hβ, ← hβ, huv])
  classical
  let cone : ℂ → ℂ := fun z =>
    if hz : z = 0 then 0 else
      (‖z‖ : ℂ) * β ⟨(‖z‖⁻¹ : ℝ) • z, mem_sphere_zero_iff_norm.2 (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)])⟩
  have hcone : ∀ z, ‖cone z‖ = ‖z‖ := fun z => by
    by_cases hz : z = 0
    · simp [cone, hz]
    · simp only [cone, dif_neg hz, norm_mul, Complex.norm_real, norm_norm, Circle.norm_coe, mul_one]
  have hcc : Continuous cone := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z = 0
    · subst hz
      have h0 : cone 0 = 0 := by simp [cone]
      rw [ContinuousAt, h0]
      exact squeeze_zero_norm (fun w => (hcone w).le)
        (by simpa using continuous_norm.tendsto (0 : ℂ))
    · have hU : IsOpen {w : ℂ | w ≠ 0} := isOpen_ne
      refine ContinuousOn.continuousAt (s := {w | w ≠ 0}) ?_ (hU.mem_nhds hz)
      rw [continuousOn_iff_continuous_domRestrict]
      have : Continuous fun w : {w : ℂ | w ≠ 0} => ((‖(w : ℂ)‖ : ℝ) : ℂ) *
          (β ⟨(‖(w : ℂ)‖⁻¹ : ℝ) • (w : ℂ), mem_sphere_zero_iff_norm.2 (by
            rw [norm_smul, norm_inv, norm_norm,
              inv_mul_cancel₀ (norm_ne_zero_iff.2 w.2)])⟩ : ℂ) := by
        refine (by fun_prop : Continuous fun w : {w : ℂ | w ≠ 0} => ((‖(w : ℂ)‖ : ℝ) : ℂ)).mul
          (continuous_subtype_val.comp (hβc.comp (Continuous.subtype_mk ?_ _)))
        exact ((continuous_norm.comp continuous_subtype_val).inv₀ fun w =>
          norm_ne_zero_iff.2 w.2).smul continuous_subtype_val
      exact this.congr fun w => by simp [cone, Set.domRestrict, show (w : ℂ) ≠ 0 from w.2]
  have hconei : Function.Injective cone := fun z w h => by
    have hn : ‖z‖ = ‖w‖ := by rw [← hcone z, ← hcone w, h]
    by_cases hz : z = 0
    · rw [hz, norm_zero] at hn
      rw [hz, norm_eq_zero.1 hn.symm]
    have hw : w ≠ 0 := fun hw => hz (norm_eq_zero.1 (by rw [hn, hw, norm_zero]))
    simp only [cone, dif_neg hz, dif_neg hw] at h
    have h' := h.trans (congrArg (fun r : ℝ => (r : ℂ) * _) hn.symm)
    have e : ‖z‖⁻¹ • z = ‖w‖⁻¹ • w := congrArg Subtype.val (hβi (Subtype.ext (mul_left_cancel₀
      (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)) h')))
    rw [← hn] at e
    exact (smul_right_injective ℂ (inv_ne_zero (norm_ne_zero_iff.2 hz))) e
  let G : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun z =>
    ⟨cone z, mem_closedBall_zero_iff.2 ((hcone z).trans_le (mem_closedBall_zero_iff.1 z.2))⟩
  have hG : Continuous G := (hcc.comp continuous_subtype_val).subtype_mk _
  refine ⟨F ∘ G, hF.comp (hG.isClosedEmbedding fun z w h => ?_).isEmbedding,
    (range_comp_subset_range _ _).trans hFH, fun z => (hFH' _).trans (by rw [← hcone z]),
    fun z u hzu => ?_⟩
  · exact Subtype.ext (hconei (congrArg Subtype.val h))
  · rw [Function.comp_apply, ← hβ u]
    refine congrArg F (Subtype.ext ?_)
    have hu : (u : ℂ) ≠ 0 := Circle.coe_ne_zero u
    have e : ∀ hmem, (⟨‖(u : ℂ)‖⁻¹ • (u : ℂ), hmem⟩ : Circle) = u := fun _ =>
      Subtype.ext (show ‖(u : ℂ)‖⁻¹ • (u : ℂ) = u by rw [Circle.norm_coe, inv_one, one_smul])
    show cone z = (β u : ℂ)
    rw [hzu]
    simp only [cone, dif_neg hu]
    refine (congrArg (fun v : Circle => ((‖(u : ℂ)‖ : ℝ) : ℂ) * (β v : ℂ)) (e _)).trans ?_
    rw [Circle.norm_coe, Complex.ofReal_one, one_mul]

/-- The square is a disc: a disc given over the square. -/
theorem boundsDiscIn_of_square {M : Type*} [TopologicalSpace M] [T2Space M] {H H' : Set M}
    {F : {p : ℂ | squareNorm p ≤ 1} → M} (hc : Continuous F) (hinj : Function.Injective F)
    (hH : ∀ p, F p ∈ H) (hH' : ∀ p, F p ∈ H' ↔ squareNorm (p : ℂ) = 1) :
    BoundsDiscIn H H' (F '' {p | squareNorm (p : ℂ) = 1}) := by
  have hN : ∀ z : ℂ, squareNorm (normTo (‖z‖ : ℂ) z) = ‖z‖ := fun z => by
    rw [squareNorm_normTo (fun h => by simp [h]), squareNorm,
      Complex.ofReal_re, Complex.ofReal_im, abs_zero, abs_norm, max_eq_left (norm_nonneg z)]
  have hback : ∀ z : ℂ, z = (squareNorm (normTo (‖z‖ : ℂ) z) / ‖normTo (‖z‖ : ℂ) z‖) •
      normTo (‖z‖ : ℂ) z := fun z => by
    by_cases hz : z = 0
    · simp [hz, normTo]
    have hs := squareNorm_pos_iff.2 hz
    have hn := norm_ne_zero_iff.2 hz
    rw [hN z]
    conv_rhs => rw [normTo, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg
      (squareNorm_nonneg _), abs_of_pos hs, smul_smul]
    have : squareNorm (‖z‖ : ℂ) = ‖z‖ := by
      simp [squareNorm]
    rw [this]
    conv_lhs => rw [← one_smul ℝ z]
    congr 1
    field_simp
  let g : closedBall (0 : ℂ) 1 → {p : ℂ | squareNorm p ≤ 1} := fun z =>
    ⟨normTo (‖(z : ℂ)‖ : ℂ) z, (hN z).trans_le (mem_closedBall_zero_iff.1 z.2)⟩
  have hg : Continuous g := (continuous_normTo (by fun_prop) continuous_subtype_val
    fun z h => by simp [h]).subtype_mk _
  refine ⟨F ∘ g, ((hc.comp hg).isClosedEmbedding (hinj.comp fun z w h => ?_)).isEmbedding,
    range_subset_iff.2 fun z => hH _, fun z => (hH' _).trans (by rw [← hN (z : ℂ)]), ?_⟩
  · have e : normTo (‖(z : ℂ)‖ : ℂ) z = normTo (‖(w : ℂ)‖ : ℂ) w := congrArg Subtype.val h
    exact Subtype.ext ((hback z).trans (by rw [e]; exact (hback w).symm))
  · rw [image_comp]
    congr 1
    refine Subset.antisymm ?_ fun p (hp : squareNorm (p : ℂ) = 1) => ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact (hN z).trans hz
    have hp0 : (p : ℂ) ≠ 0 := fun h => by
      rw [h] at hp
      simp [squareNorm] at hp
    set v := ‖(p : ℂ)‖⁻¹ • (p : ℂ) with hv
    have hv1 : ‖v‖ = 1 := by
      rw [hv, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hp0)]
    refine ⟨⟨v, mem_closedBall_zero_iff.2 hv1.le⟩, hv1, Subtype.ext ?_⟩
    show normTo (‖v‖ : ℂ) v = (p : ℂ)
    rw [hv1, hv, normTo_smul (inv_pos.2 (norm_pos_iff.2 hp0))]
    refine normTo_of_eq ?_
    rw [hp]
    simp [squareNorm]

/-- A map of a compact space that is constant on the fibres of another descends to its range. -/
theorem exists_continuous_descend {Z X Y : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] {u : Z → X} {v : Z → Y}
    (hu : Continuous u) (hv : Continuous v) (h : ∀ a b, u a = u b → v a = v b) :
    ∃ k : range u → range v, Continuous k ∧
      ∀ a, k (rangeFactorization u a) = rangeFactorization v a := by
  have hq : IsQuotientMap (rangeFactorization u) :=
    IsQuotientMap.of_surjective_continuous rangeFactorization_surjective hu.rangeFactorization
  refine ⟨fun x => rangeFactorization v x.2.choose, ?_, fun a => ?_⟩
  · rw [hq.continuous_iff]
    refine hv.rangeFactorization.congr fun a => Subtype.ext ?_
    exact h _ _ (rangeFactorization u a).2.choose_spec.symm
  · exact Subtype.ext (h _ _ (rangeFactorization u a).2.choose_spec)

/-- The ranges of two maps of a compact space with the same fibres are homeomorphic. -/
theorem exists_homeomorph_range {Z X Y : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y] {f : Z → X} {g : Z → Y}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ a b, f a = f b ↔ g a = g b) :
    ∃ e : range f ≃ₜ range g, ∀ a, e (rangeFactorization f a) = rangeFactorization g a := by
  obtain ⟨k, hk, hk'⟩ := exists_continuous_descend hf hg fun a b => (h a b).1
  obtain ⟨l, hl, hl'⟩ := exists_continuous_descend hg hf fun a b => (h a b).2
  refine ⟨⟨⟨k, l, fun x => ?_, fun y => ?_⟩, hk, hl⟩, hk'⟩
  · obtain ⟨a, rfl⟩ := rangeFactorization_surjective x
    rw [hk', hl']
  · obtain ⟨a, rfl⟩ := rangeFactorization_surjective y
    rw [hl', hk']

/-- A homeomorphism of the space matches the frontiers. -/
theorem mem_frontier_iff_of_mem_iff {X : Type*} [TopologicalSpace X] (K : X ≃ₜ X) {A B : Set X}
    (h : ∀ x, K x ∈ B ↔ x ∈ A) (x : X) : K x ∈ frontier B ↔ x ∈ frontier A := by
  rw [← show K ⁻¹' B = A from ext h, ← K.preimage_frontier]
  rfl

/-- The boundary of the model with one handle is the double of the square solid torus. -/
theorem exists_doublePresentation :
    ∃ L : Bool → ringBody → frontier (Trisection.model 1),
      (∀ b, Continuous (L b) ∧ Function.Injective (L b)) ∧ (∀ x, ∃ b y, L b y = x) ∧
      ∀ y y', L true y = L false y' ↔ y = y' ∧ squareNorm (cross y) = 1 := by
  obtain ⟨K, hK⟩ := exists_homeomorph_ringBody
  obtain ⟨e₀, he₀⟩ := exists_homeomorph_smoothHandlebody_handlebody 1
  set ψ : ringBody ≃ₜ smoothHandlebody 1 :=
    (K.subtype fun y => (hK y).symm).trans e₀.symm with hψ
  have hfr : ∀ y : ringBody, (ψ y : EuclideanSpace ℝ (Fin 3)) ∈ frontier (smoothHandlebody 1) ↔
      squareNorm (cross y) = 1 := fun y => by
    refine (he₀ (ψ y)).trans ?_
    rw [show e₀ (ψ y) = K.subtype (fun y => (hK y).symm) y from e₀.apply_symm_apply _]
    show K (y : ℂ × ℝ) ∈ frontier (handlebody 1) ↔ _
    rw [mem_frontier_iff_of_mem_iff K hK, frontier_ringBody]
    rfl
  have hone : ((-1 : ℝ)) ^ 2 = 1 := by norm_num
  obtain ⟨eT, hTd, hTf⟩ := Model.exists_homeomorph_half 1 (one_pow 2)
  obtain ⟨eF, hFd, hFf⟩ := Model.exists_homeomorph_half 1 hone
  refine ⟨fun b y => Bool.rec (eF.symm (ψ y) : frontier (Trisection.model 1))
    (eT.symm (ψ y) : frontier (Trisection.model 1)) b, ?_, fun x => ?_, fun y y' => ?_⟩
  · rintro (_ | _)
    · exact ⟨continuous_subtype_val.comp (eF.symm.continuous.comp ψ.continuous),
        Subtype.val_injective.comp (eF.symm.injective.comp ψ.injective)⟩
    · exact ⟨continuous_subtype_val.comp (eT.symm.continuous.comp ψ.continuous),
        Subtype.val_injective.comp (eT.symm.injective.comp ψ.injective)⟩
  · rcases le_total 0 ((x : EuclideanSpace ℝ (Fin 4)) 3) with h | h
    · exact ⟨true, ψ.symm (eT ⟨x, show 0 ≤ 1 * (x : EuclideanSpace ℝ (Fin 4)) 3 by
        rwa [one_mul]⟩), by simp⟩
    · exact ⟨false, ψ.symm (eF ⟨x, show 0 ≤ -1 * (x : EuclideanSpace ℝ (Fin 4)) 3 by
        linarith⟩), by simp⟩
  show ((eT.symm (ψ y) : frontier (Trisection.model 1)) = eF.symm (ψ y')) ↔ _
  constructor
  · intro h
    have hψ' : ψ y = ψ y' := Subtype.ext (by
      rw [← eT.apply_symm_apply (ψ y), ← eF.apply_symm_apply (ψ y'), hTd, hFd, h])
    refine ⟨ψ.injective hψ', (hfr y).1 ?_⟩
    have h1 : 0 ≤ 1 * ((eT.symm (ψ y) : frontier (Trisection.model 1)) :
      EuclideanSpace ℝ (Fin 4)) 3 := (eT.symm (ψ y)).2
    have h2 : 0 ≤ -1 * ((eT.symm (ψ y) : frontier (Trisection.model 1)) :
      EuclideanSpace ℝ (Fin 4)) 3 := h ▸ (eF.symm (ψ y')).2
    simpa using (hTf (eT.symm (ψ y))).1 (by linarith)
  · rintro ⟨rfl, hy⟩
    have h0 := (hTf (eT.symm (ψ y))).2 (by simpa using (hfr y).2 hy)
    have hm : 0 ≤ -1 * ((eT.symm (ψ y) : frontier (Trisection.model 1)) :
        EuclideanSpace ℝ (Fin 4)) 3 := by rw [h0, mul_zero]
    refine congrArg Subtype.val (eF.injective
      (a₁ := ⟨(eT.symm (ψ y) : frontier (Trisection.model 1)), hm⟩) (a₂ := eF.symm (ψ y))
      (Subtype.ext ?_))
    rw [hFd, eF.apply_symm_apply, ← hTd, eT.apply_symm_apply]

/-- The closed trapezoid on the side of the sign `s`. -/
def tunnelHole (s : ℝ) : Set ℂ := {q | |s * q.re - 2| ≤ 1 / 2 ∧ |q.im| ≤ s * q.re / 8}

/-- The boundary of the middle cross-section of a tunnel, in the solid torus with tunnels. -/
def tunnelEquator (s : ℝ) : Set tunnelBody :=
  {p | (p : ℂ × ℝ) ∈ tunnelHole s ×ˢ ({0} : Set ℝ) ∧ (p : ℂ × ℝ) ∈ frontier tunnelBody}

/-- **The splitting by two tunnels**: the solid torus with tunnels in the boundary of the model
with one handle, the handlebody on its other side, and the discs. -/
theorem exists_tunnelSplitting :
    ∃ (J : tunnelBody → frontier (Trisection.model 1))
      (H₂ : Set (frontier (Trisection.model 1))),
      IsEmbedding J ∧ IsHeegaardSplitting 3 (range J) H₂ ∧
      (∀ p, J p ∈ H₂ ↔ (p : ℂ × ℝ) ∈ frontier tunnelBody) ∧
      (∀ G : closedBall (0 : ℂ) 1 → tunnelBody, Continuous G → Function.Injective G →
        (∀ z, (G z : ℂ × ℝ) ∈ frontier tunnelBody ↔ ‖(z : ℂ)‖ = 1) →
        (∀ z, (G z : ℂ × ℝ).1 ∉ closedHoles) →
        ∃ F : closedBall (0 : ℂ) 1 → frontier (Trisection.model 1), IsEmbedding F ∧ range F ⊆ H₂ ∧
          (∀ z : closedBall (0 : ℂ) 1, F z ∈ range J ↔ ‖(z : ℂ)‖ = 1) ∧
          ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → F z = J (G z)) ∧
      ∀ s : ℝ, s = 1 ∨ s = -1 → BoundsDiscIn H₂ (range J) (J '' tunnelEquator s) := by
  obtain ⟨L, hL, hcover, hglue⟩ := exists_doublePresentation
  have : CompactSpace ringBody := isCompact_iff_compactSpace.1 isCompact_ringBody
  have : CompactSpace tunnelBody := isCompact_iff_compactSpace.1 isCompact_tunnelBody
  have hbar : IsClosed barBody := isClosed_closedHoles.prod isClosed_Icc
  have : CompactSpace barBody := isCompact_iff_compactSpace.1
    (isCompact_ringBody.of_isClosed_subset hbar barBody_subset_ringBody)
  set ι : barBody → ringBody := inclusion barBody_subset_ringBody
  set J : tunnelBody → frontier (Trisection.model 1) :=
    fun p => L true ⟨p, p.2.1⟩
  set f : ringBody ⊕ barBody → frontier (Trisection.model 1) :=
    Sum.elim (L false) (L true ∘ ι)
  set g : ringBody ⊕ barBody → ℂ × ℝ :=
    Sum.elim (fun y => ringMap y) (fun y => archMap y) with hg
  have hJc : Continuous J := (hL true).1.comp (continuous_subtype_val.subtype_mk _)
  have hJi : Function.Injective J := fun p q h =>
    Subtype.ext (congrArg (fun y : ringBody => (y : ℂ × ℝ)) ((hL true).2 h))
  have hfc : Continuous f :=
    (hL false).1.sumElim ((hL true).1.comp (continuous_inclusion barBody_subset_ringBody))
  have hgc : Continuous g := continuousOn_ringMap.domRestrict.sumElim
    continuousOn_archMap.domRestrict
  have hedge : ∀ y : barBody, squareNorm (cross y) = 1 → |(y : ℂ × ℝ).2| = 1 := fun y h => by
    by_contra hn
    exact (squareNorm_cross_lt_of_mem_barBody y.2 hn).ne h
  have hcross : ∀ (y : ringBody) (b : barBody),
      L false y = L true (ι b) ↔ ringMap y = archMap b := fun y b => by
    rw [eq_comm, hglue]
    constructor
    · rintro ⟨rfl, h⟩
      exact ringMap_eq_archMap b.2.1 ((abs_eq zero_le_one).1 (hedge b h))
    · intro h
      have hz := abs_eq_one_of_archMap_mem_rimBody b.2
        (h ▸ image_ringMap ▸ mem_image_of_mem ringMap y.2)
      have hb : ringMap y = ringMap b :=
        h.trans (ringMap_eq_archMap b.2.1 ((abs_eq zero_le_one).1 hz)).symm
      refine ⟨Subtype.ext (injOn_ringMap y.2 (barBody_subset_ringBody b.2) hb).symm, ?_⟩
      refine le_antisymm (ι b).2 ?_
      show 1 ≤ squareNorm (cross (b : ℂ × ℝ))
      exact hz.ge.trans (le_max_right _ _)
  have hfg : ∀ a b, f a = f b ↔ g a = g b := by
    rintro (a | a) (b | b)
    · exact ((hL false).2.eq_iff.trans Subtype.ext_iff).trans
        (injOn_ringMap.eq_iff a.2 b.2).symm
    · exact hcross a b
    · exact eq_comm.trans ((hcross b a).trans eq_comm)
    · exact (((hL true).2.comp (inclusion_injective barBody_subset_ringBody)).eq_iff.trans
        Subtype.ext_iff).trans (injOn_archMap.eq_iff a.2 b.2).symm
  obtain ⟨e, he⟩ := exists_homeomorph_range hfc hgc hfg
  have hgr : range g = archBody := by
    rw [hg, Sum.elim_range, ← rimBody_union_arches, ← image_ringMap, ← image_archMap,
      image_eq_range, image_eq_range]
  -- the points of the second piece in the first one
  have hmemF : ∀ y : ringBody, L false y ∈ range J ↔
      squareNorm (cross y) = 1 ∧ (y : ℂ × ℝ).1 ∉ openHoles := fun y => by
    constructor
    · rintro ⟨p, hp⟩
      obtain ⟨rfl, h⟩ := (hglue _ _).1 hp
      exact ⟨h, p.2.2⟩
    · rintro ⟨h, hq⟩
      exact ⟨⟨y, y.2, hq⟩, (hglue y y).2 ⟨rfl, h⟩⟩
  have hmemT : ∀ y : ringBody, L true y ∈ range J ↔ (y : ℂ × ℝ).1 ∉ openHoles := fun y => by
    constructor
    · rintro ⟨p, hp⟩
      obtain rfl := (hL true).2 hp
      exact p.2.2
    · exact fun hq => ⟨⟨y, y.2, hq⟩, rfl⟩
  have hJH : ∀ p, J p ∈ range f ↔ (p : ℂ × ℝ) ∈ frontier tunnelBody := fun p => by
    rw [frontier_tunnelBody]
    constructor
    · rintro ⟨y | y, hy⟩
      · exact ⟨p.2, Or.inl ((hglue _ _).1 hy.symm).2⟩
      · have e : (y : ℂ × ℝ) = p :=
          congrArg (fun y : ringBody => (y : ℂ × ℝ)) ((hL true).2 hy)
        exact ⟨p.2, Or.inr (e ▸ y.2.1)⟩
    · rintro ⟨-, h | h⟩
      · exact ⟨Sum.inl ⟨p, p.2.1⟩, ((hglue _ _).2 ⟨rfl, h⟩).symm⟩
      · exact ⟨Sum.inr ⟨p, h, abs_le.1 (mem_ringBody_iff.1 p.2.1).2⟩, rfl⟩
  have hfront : ∀ a, f a ∈ range J ↔ g a ∉ archInterior := by
    rintro (y | y)
    · refine (hmemF y).trans ?_
      show _ ↔ ringMap y ∉ archInterior
      rw [ringMap_mem_archInterior_iff y.2, not_or, not_lt, not_and]
      refine ⟨fun h => ⟨h.1.ge, fun _ => h.2⟩,
        fun h => ⟨le_antisymm y.2 h.1, fun hq => ?_⟩⟩
      exact h.2 (hedge ⟨y, openHoles_subset_closedHoles hq,
        abs_le.1 (mem_ringBody_iff.1 y.2).2⟩ (le_antisymm y.2 h.1)) hq
    · exact (hmemT (ι y)).trans (not_congr (archMap_mem_archInterior_iff y.2).symm)
  have hsplit : IsHeegaardSplitting 3 (range J) (range f) := by
    obtain ⟨K, hK⟩ := exists_homeomorph_tunnelBody
    obtain ⟨K', hK'⟩ := exists_homeomorph_archBody
    refine ⟨eq_univ_of_forall fun x => ?_,
      ⟨(hJc.isClosedEmbedding hJi).isEmbedding.toHomeomorph.symm.trans
        (K.subtype fun y => (hK y).symm), ?_⟩,
      ⟨(e.trans (Homeomorph.setCongr hgr)).trans (K'.subtype fun y => (hK' y).symm), ?_⟩⟩
    · obtain ⟨_ | _, y, rfl⟩ := hcover x
      · exact Or.inr ⟨Sum.inl y, rfl⟩
      · by_cases hq : (y : ℂ × ℝ).1 ∈ openHoles
        · exact Or.inr ⟨Sum.inr ⟨y, openHoles_subset_closedHoles hq,
            abs_le.1 (mem_ringBody_iff.1 y.2).2⟩, rfl⟩
        · exact Or.inl ((hmemT y).2 hq)
    · rintro ⟨_, p, rfl⟩
      refine (hJH p).trans ?_
      have : (hJc.isClosedEmbedding hJi).isEmbedding.toHomeomorph.symm ⟨J p, p, rfl⟩ = p :=
        (hJc.isClosedEmbedding hJi).isEmbedding.toHomeomorph.symm_apply_apply p
      show _ ↔ K (((hJc.isClosedEmbedding hJi).isEmbedding.toHomeomorph.symm ⟨J p, p, rfl⟩ :
        tunnelBody) : ℂ × ℝ) ∈ frontier (handlebody 3)
      rw [this, mem_frontier_iff_of_mem_iff K hK]
    · rintro ⟨_, a, rfl⟩
      refine (hfront a).trans ?_
      show _ ↔ K' (e (rangeFactorization f a) : ℂ × ℝ) ∈ frontier (handlebody 3)
      rw [he, mem_frontier_iff_of_mem_iff K' hK', frontier_archBody]
      exact ⟨fun h => ⟨hgr ▸ mem_range_self a, h⟩, fun h => h.2⟩
  refine ⟨J, range f, (hJc.isClosedEmbedding hJi).isEmbedding, hsplit, hJH,
    fun G hGc hGi hGf hGh => ?_, fun s hs => ?_⟩
  · let F : closedBall (0 : ℂ) 1 → frontier (Trisection.model 1) := fun z =>
      L false ⟨G z, (G z).2.1⟩
    have hcore : ∀ z, (G z : ℂ × ℝ) ∈ frontier tunnelBody ↔
        squareNorm (cross (G z : ℂ × ℝ)) = 1 := fun z => by
      rw [frontier_tunnelBody]
      exact ⟨fun h => h.2.resolve_right (hGh z), fun h => ⟨(G z).2, Or.inl h⟩⟩
    refine ⟨F, ((hL false).1.comp ((continuous_subtype_val.comp hGc).subtype_mk _)
      |>.isClosedEmbedding fun z w h => hGi (Subtype.ext (congrArg
        (fun y : ringBody => (y : ℂ × ℝ)) ((hL false).2 h)))).isEmbedding,
      range_subset_iff.2 fun z => ⟨Sum.inl ⟨G z, (G z).2.1⟩, rfl⟩,
      fun z => ?_, fun z hz => ?_⟩
    · rw [hmemF, ← hGf z, hcore z]
      exact and_iff_left (G z).2.2
    · exact ((hglue _ _).2 ⟨rfl, (hcore z).1 ((hGf z).2 hz)⟩).symm
  · have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> ring
    have habs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
    set Ψ : ℂ → ℂ × ℝ := fun p =>
      ((⟨s * (2 + p.re / 2), (2 + p.re / 2) * p.im / 8⟩ : ℂ), 0) with hΨ
    have hΨc : Continuous Ψ :=
      (Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop : Continuous fun p : ℂ =>
        (s * (2 + p.re / 2), (2 + p.re / 2) * p.im / 8))).prodMk continuous_const
    have hpos : ∀ p : ℂ, squareNorm p ≤ 1 → 0 < 2 + p.re / 2 := fun p hp => by
      linarith [(abs_le.1 (squareNorm_le_iff.1 hp).1).1]
    -- the disc in the cross-section
    have hin : ∀ p : ℂ, squareNorm p ≤ 1 →
        Ψ p ∈ barBody ∧ ((Ψ p).1 ∈ openHoles ↔ squareNorm p < 1) := fun p hp => by
      obtain ⟨h1, h2⟩ := squareNorm_le_iff.1 hp
      obtain ⟨h1a, h1b⟩ := abs_le.1 h1
      have e1 : |(|s * (2 + p.re / 2)| - 2)| = |p.re| / 2 := by
        rw [abs_mul, habs, one_mul, abs_of_pos (hpos p hp), add_sub_cancel_left, abs_div, abs_two]
      have e2 : |(2 + p.re / 2) * p.im / 8| = (2 + p.re / 2) * |p.im| / 8 := by
        rw [abs_div, abs_mul, abs_of_pos (hpos p hp), abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      have e3 : |s * (2 + p.re / 2)| / 8 = (2 + p.re / 2) * 1 / 8 := by
        rw [abs_mul, habs, one_mul, mul_one, abs_of_pos (hpos p hp)]
      have hp' := hpos p hp
      refine ⟨⟨⟨?_, ?_⟩, by norm_num⟩, ?_⟩
      · show |(|s * (2 + p.re / 2)| - 2)| ≤ 1 / 2
        rw [e1]
        linarith
      · show |(2 + p.re / 2) * p.im / 8| ≤ |s * (2 + p.re / 2)| / 8
        rw [e2, e3]
        gcongr
      · show |(|s * (2 + p.re / 2)| - 2)| < 1 / 2 ∧
          |(2 + p.re / 2) * p.im / 8| < |s * (2 + p.re / 2)| / 8 ↔ _
        rw [e1, e2, e3, squareNorm_lt_iff, div_lt_div_iff_of_pos_right two_pos,
          div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 8), mul_lt_mul_iff_right₀ hp']
    let F : {p : ℂ | squareNorm p ≤ 1} → frontier (Trisection.model 1) := fun p =>
      L true (ι ⟨Ψ p, (hin p p.2).1⟩)
    have hF : ∀ p, F p ∈ range J ↔ squareNorm (p : ℂ) = 1 := fun p => by
      refine (hmemT _).trans ((not_congr (hin p p.2).2).trans ?_)
      exact ⟨fun h => le_antisymm p.2 (not_lt.1 h), fun h h' => h'.ne h⟩
    have h := boundsDiscIn_of_square (H := range f) (H' := range J) (F := F)
      ((hL true).1.comp ((continuous_inclusion barBody_subset_ringBody).comp
        ((hΨc.comp continuous_subtype_val).subtype_mk _)))
      (fun p q h => by
        have h' : Ψ p = Ψ q := congrArg Subtype.val ((hL true).2 h)
        have h1 := congrArg (fun y : ℂ × ℝ => s * y.1.re) h'
        have h2 := congrArg (fun y : ℂ × ℝ => y.1.im) h'
        simp only [hΨ, ← mul_assoc, hs2, one_mul] at h1 h2
        have e : (p : ℂ).re = (q : ℂ).re := by linarith
        rw [← e] at h2
        exact Subtype.ext (Complex.ext e (mul_left_cancel₀ (hpos p p.2).ne' (by linarith))))
      (fun p => ⟨Sum.inr ⟨Ψ p, (hin p p.2).1⟩, rfl⟩) hF
    convert h using 1
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨w, ⟨⟨⟨h1, h2⟩, h3⟩, hwf⟩, rfl⟩
      obtain ⟨h1a, h1b⟩ := abs_le.1 h1
      have hw : 0 < s * (w : ℂ × ℝ).1.re := by linarith
      let p : ℂ := ⟨2 * (s * (w : ℂ × ℝ).1.re - 2), 8 * (w : ℂ × ℝ).1.im / (s * (w : ℂ × ℝ).1.re)⟩
      have hp : squareNorm p ≤ 1 := squareNorm_le_iff.2
        ⟨abs_le.2 ⟨by simp [p]; linarith, by simp [p]; linarith⟩, by
          show |8 * (w : ℂ × ℝ).1.im / (s * (w : ℂ × ℝ).1.re)| ≤ 1
          rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos hw,
            div_le_one hw]
          linarith⟩
      have hpw : Ψ p = w := by
        refine Prod.ext (Complex.ext ?_ ?_) (mem_singleton_iff.1 h3).symm
        · show s * (2 + 2 * (s * (w : ℂ × ℝ).1.re - 2) / 2) = (w : ℂ × ℝ).1.re
          linear_combination (w : ℂ × ℝ).1.re * hs2
        · show (2 + 2 * (s * (w : ℂ × ℝ).1.re - 2) / 2) *
            (8 * (w : ℂ × ℝ).1.im / (s * (w : ℂ × ℝ).1.re)) / 8 = (w : ℂ × ℝ).1.im
          rw [show 2 + 2 * (s * (w : ℂ × ℝ).1.re - 2) / 2 = s * (w : ℂ × ℝ).1.re by ring,
            mul_div_cancel₀ _ hw.ne']
          ring
      have hFw : F ⟨p, hp⟩ = J w := congrArg (L true) (Subtype.ext hpw)
      exact ⟨⟨p, hp⟩, (hF _).1 (hFw ▸ mem_range_self w), hFw⟩
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨w, hw⟩ := (hF p).2 hp
      have hwp : (w : ℂ × ℝ) = Ψ p := congrArg Subtype.val ((hL true).2 hw)
      refine ⟨w, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, hw⟩
      · show |s * (w : ℂ × ℝ).1.re - 2| ≤ 1 / 2
        have := (squareNorm_le_iff.1 p.2).1
        rw [hwp, show s * (Ψ p).1.re - 2 = (p : ℂ).re / 2 by
          simp only [hΨ, ← mul_assoc, hs2, one_mul]; ring, abs_div, abs_two]
        linarith
      · show |(w : ℂ × ℝ).1.im| ≤ s * (w : ℂ × ℝ).1.re / 8
        rw [hwp]
        have := (hin p p.2).1.1.2
        simp only [hΨ, abs_mul, habs, one_mul, abs_of_pos (hpos p p.2)] at this
        simpa only [hΨ, ← mul_assoc, hs2, one_mul, abs_mul, abs_of_pos (hpos p p.2)] using this
      · rw [hwp]
        rfl
      · exact (hJH w).1 (hw ▸ ⟨Sum.inr ⟨Ψ p, (hin p p.2).1⟩, rfl⟩)

end HandleCalculus.DiagramModels

end
