import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Square.Handle
import Canon.Lemmas.RelativeCohomology.Homotopy
import Canon.Lemmas.RelativeCohomology.Triple
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Casson.WalkerData

/-!
# Two-cocycles of the trace

A two-cocycle of the trace which vanishes on the incoming end is a coboundary on the cylinder,
and on the complement of the middle disc `0 × D²` of the handle, which deforms into the cylinder;
so it is, up to a coboundary, a cocycle which vanishes off that disc.  On the handle every
two-cocycle is a coboundary.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.TraceSquare.exists_primitive_cylinder`.
*
  `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.TraceSquare.exists_vanishing_off_middleDisc`.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.TraceSquare.exists_primitive_handle`. -/

open Set Metric Filter Topology AlgebraicTopology CategoryTheory Simplicial Opposite

open SingularSimplex

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.TraceSquare

open _root_.FloerTheory.NegativeDefinite.TraceSquare

open FurtherProofs.DInvariant

variable {R : Type} [CommRing R] {A : Type} [AddCommGroup A] [Module R A]

/-- A one-cochain whose coboundary vanishes on the image of a map pulls back to a cocycle. -/
theorem mem_oneCocycles_comap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(Y, X))
    {φ : singularCochain X A 1} {Z : Set X} (hf : ∀ y, f y ∈ Z)
    (hφ : IsVanishingOn (singularCoboundary R X A 1 φ) Z) :
    singularCochainMap R A 1 f φ ∈ SingularCochain.oneCocycles Y A := by
  have h : singularCochainMap R A 1 f φ ∈ singularCocyclesB R Y A 1 := by
    rw [mem_singularCocycles_iff, ← singularCochainMap_singularCoboundary R A 1 f φ]
    funext σ
    rw [singularCochainMap_apply]
    exact hφ _ fun _ => hf _
  rwa [singularCocycles_one_eq] at h

/-- The value of a coboundary on an affine triangle. -/
theorem singularCoboundary_affineSimplex_two {X : Type} [TopologicalSpace X] {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    (g : C(E, X)) (θ : singularCochain X A 1) (P : Fin 3 → E) :
    singularCoboundary R X A 1 θ (affineSimplex g P) =
      θ (seg g (P 1) (P 2)) - θ (seg g (P 0) (P 2)) + θ (seg g (P 0) (P 1)) := by
  have hP : P = ![P 0, P 1, P 2] := by
    funext i; fin_cases i <;> rfl
  rw [singularCoboundary_apply_eq_sum, Fin.sum_univ_three, hP]
  change _ = θ (seg g (P 1) (P 2)) - θ (seg g (P 0) (P 2)) + θ (seg g (P 0) (P 1))
  rw [show affineSimplex g ![P 0, P 1, P 2] = tri g (P 0) (P 1) (P 2) from rfl, δ_zero_tri,
    δ_one_tri, δ_two_tri]
  simp [sub_eq_add_neg]

/-- On a rational homology sphere the rational cocycles vanish on loops. -/
theorem map_seg_eq_zero_of_isRationalHomologySphere {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M)
    {φ : singularCochain M ℚ 1} (hφ : φ ∈ SingularCochain.oneCocycles M ℚ) (L : C(ℝ, M))
    (hL : L 0 = L 1) : φ (seg L 0 1) = 0 := by
  let γ : Path (L 0) (L 0) :=
    { toFun := fun t => L t
      continuous_toFun := L.continuous.comp continuous_subtype_val
      source' := rfl
      target' := hL.symm }
  rw [seg_eq_ofPath L 0 1 γ fun t => by simp [γ]]
  have := hM.finite_abelianization (L 0)
  set g := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
  let θ : Additive (Abelianization (FundamentalGroup M (L 0))) →+ ℚ :=
    MonoidHom.toAdditiveLeft (Abelianization.lift
      (AddMonoidHom.toMultiplicativeRight (SingularCochain.loopHom (L 0) ⟨φ, hφ⟩)))
  have h : θ (Additive.ofMul (Abelianization.of g)) = φ (ofPath γ) := rfl
  have hfin : addOrderOf (Additive.ofMul (Abelianization.of g)) ≠ 0 :=
    (isOfFinAddOrder_of_finite _).addOrderOf_pos.ne'
  have h0 := congrArg θ (addOrderOf_nsmul_eq_zero (Additive.ofMul (Abelianization.of g)))
  rw [map_nsmul, map_zero θ, h] at h0
  exact (smul_eq_zero.1 h0).resolve_left hfin

variable {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N}
  {S : Manifold.FramedSphere.Embedding M.orientation 1 2}
  {c : M.carrier × unitInterval → W.carrier} {h : Plane × Plane → W.carrier}

/-- The complement of the middle disc of the handle. -/
def middleCompl (h : Plane × Plane → W.carrier) : Set W.carrier :=
  (h '' ({0} ×ˢ closedBall (0 : Plane) 1))ᶜ

/-- The cylinder as a map. -/
def cylinderMap (hS : S.IsTraceWith N.orientation W.orientation
    (Sum.elim W.inEnd W.outEnd) c h) : C(M.carrier × unitInterval, W.carrier) :=
  ⟨c, hS.1.continuous⟩

/-- The handle as a map. -/
def fullHandleMap (hS : S.IsTraceWith N.orientation W.orientation
    (Sum.elim W.inEnd W.outEnd) c h) : C(↥fullHandle, W.carrier) :=
  ⟨fun q => h q, hS.2.1.domRestrict⟩

theorem isOpen_middleCompl (hS : S.IsTraceWith N.orientation W.orientation
    (Sum.elim W.inEnd W.outEnd) c h) : IsOpen (middleCompl h) :=
  ((isCompact_singleton.prod (isCompact_closedBall _ _)).image_of_continuousOn
    (hS.2.1.mono (prod_mono (singleton_subset_iff.2 (mem_closedBall_self zero_le_one))
      subset_rfl))).isClosed.isOpen_compl

/-- The cylinder misses the middle disc. -/
theorem range_subset_middleCompl (hS : S.IsTraceWith N.orientation W.orientation
    (Sum.elim W.inEnd W.outEnd) c h) : range c ⊆ middleCompl h := by
  rintro w hw ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
  rw [mem_singleton_iff] at hu
  subst hu
  exact handle_notMem_range hS ⟨mem_ball_self one_pos, hv⟩ hw

/-- A point of the handle off the middle disc. -/
theorem handle_mem_middleCompl (hS : S.IsTraceWith N.orientation W.orientation
    (Sum.elim W.inEnd W.outEnd) c h) {q : Plane × Plane} (hq : q ∈ fullHandle) (h0 : q.1 ≠ 0) :
    h q ∈ middleCompl h := by
  rintro ⟨p, ⟨hp1, hp2⟩, hpq⟩
  rw [mem_singleton_iff] at hp1
  have := hS.2.2.1 (show p ∈ fullHandle from
    ⟨hp1.symm ▸ mem_closedBall_self zero_le_one, hp2⟩) hq hpq
  exact h0 (this ▸ hp1)

theorem inEnd_mem_middleCompl (hS : S.IsTraceWith N.orientation W.orientation
    (Sum.elim W.inEnd W.outEnd) c h) (x : M.carrier) : W.inEnd x ∈ middleCompl h :=
  range_subset_middleCompl hS ⟨_, (inEnd_eq hS x).symm⟩

variable (R A) in
/-- The classes of the cylinder relative to its bottom vanish. -/
theorem subsingleton_cylinder (n : ℕ) :
    Subsingleton (relativeCohomology R (M.carrier × unitInterval) A (univ ×ˢ {0}) n) := by
  refine relativeCohomology.subsingleton_of_homotopy R A n
    ⟨fun p => (p.2.1, ⟨(1 - (p.1 : ℝ)) * (p.2.2 : ℝ),
      mul_nonneg (unitInterval.one_minus_nonneg _) p.2.2.2.1,
      mul_le_one₀ (unitInterval.one_minus_le_one _) p.2.2.2.1 p.2.2.2.2⟩),
      (continuous_fst.comp continuous_snd).prodMk (Continuous.subtype_mk
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))) _)⟩
    (fun x => Prod.ext rfl (Subtype.ext (by simp))) (fun t x hx => ⟨mem_univ _, ?_⟩)
    fun x => ⟨mem_univ _, Subtype.ext (by simp)⟩
  simp only [mem_prod, mem_univ, true_and, mem_singleton_iff] at hx ⊢
  exact Subtype.ext (by simp [hx])

/-- **A primitive on the cylinder.**  A two-cocycle which vanishes on the incoming end is on the
cylinder the coboundary of a cochain which vanishes on the bottom. -/
theorem exists_primitive_cylinder (hS : S.IsTraceWith N.orientation W.orientation
    (Sum.elim W.inEnd W.outEnd) c h) {x : singularCochain W.carrier A 2}
    (hx : singularCoboundary R W.carrier A 2 x = 0) (hxM : IsVanishingOn x (range W.inEnd)) :
    ∃ K : singularCochain (M.carrier × unitInterval) A 1,
      IsVanishingOn K (univ ×ˢ {0}) ∧
      singularCoboundary R (M.carrier × unitInterval) A 1 K =
        singularCochainMap R A 2 (cylinderMap hS) x := by
  have hφ : singularCochainMap R A 2 (cylinderMap hS) x ∈
      relativeCocycles R (M.carrier × unitInterval) A (univ ×ˢ {0}) 2 := by
    refine mem_relativeCocycles_iff.2 ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, ?_⟩
    · rw [singularCochainMap_apply]
      refine hxM _ fun s => ?_
      obtain ⟨-, h0⟩ := hσ s
      rw [mem_singleton_iff] at h0
      refine ⟨(SingularSimplex.toMap σ s).1, ?_⟩
      rw [inEnd_eq hS, ← h0]
      rfl
    · rw [← singularCochainMap_singularCoboundary R A 2 (cylinderMap hS) x, hx, map_zero]
  obtain ⟨K, hK, hKd⟩ := mem_relativeCoboundaries_succ_iff.1
    (haveI := subsingleton_cylinder (M := M) R A 2; mem_relativeCoboundaries_of_subsingleton hφ)
  exact ⟨K, mem_relativeCochains_iff_forall.1 hK, hKd⟩

/-- Moving a vector outwards to the unit circle. -/
def radialStep (t : ℝ) (q : Plane × Plane) : Plane × Plane :=
  (((1 - t) + t * ‖q.1‖⁻¹) • q.1, q.2)

theorem norm_radialStep (t : unitInterval) {q : Plane × Plane} (h0 : q.1 ≠ 0) :
    ‖(radialStep t q).1‖ = (1 - (t : ℝ)) * ‖q.1‖ + t := by
  have hn : 0 < ‖q.1‖ := norm_pos_iff.2 h0
  show ‖((1 - (t : ℝ)) + (t : ℝ) * ‖q.1‖⁻¹) • q.1‖ = _
  rw [norm_smul, Real.norm_of_nonneg (add_nonneg (unitInterval.one_minus_nonneg t)
    (mul_nonneg t.2.1 (inv_nonneg.2 hn.le))), add_mul, mul_assoc, inv_mul_cancel₀ hn.ne', mul_one]

theorem radialStep_mem (t : unitInterval) {q : Plane × Plane} (hq : q ∈ fullHandle)
    (h0 : q.1 ≠ 0) : radialStep t q ∈ fullHandle ∧ (radialStep t q).1 ≠ 0 := by
  have hn : 0 < ‖q.1‖ := norm_pos_iff.2 h0
  have h1 := mem_closedBall_zero_iff.1 hq.1
  have he := norm_radialStep t h0
  refine ⟨⟨mem_closedBall_zero_iff.2 ?_, hq.2⟩, norm_pos_iff.1 ?_⟩ <;> rw [he]
  · nlinarith [t.2.1, t.2.2]
  · rcases eq_or_lt_of_le t.2.2 with ht | ht
    · rw [ht]; norm_num
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 ht) hn) t.2.1

theorem radialStep_zero (q : Plane × Plane) : radialStep 0 q = q := by
  simp [radialStep]

theorem radialStep_of_norm_eq_one (t : ℝ) {q : Plane × Plane} (h1 : ‖q.1‖ = 1) :
    radialStep t q = q := by
  simp [radialStep, h1]

/-- The complement of the middle disc deforms into the cylinder, which is fixed. -/
theorem exists_deformation (hS : S.IsTraceWith N.orientation W.orientation
    (Sum.elim W.inEnd W.outEnd) c h) :
    ∃ H : C(unitInterval × ↥(middleCompl h), ↥(middleCompl h)),
      (∀ p, H (0, p) = p) ∧
      (∀ t (p : ↥(middleCompl h)), (p : W.carrier) ∈ range c → H (t, p) = p) ∧
      ∀ p, (H (1, p) : W.carrier) ∈ range c := by
  classical
  have : CompactSpace ↥fullHandle := isCompact_iff_compactSpace.1
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  set g : ↥fullHandle → W.carrier := fun q => h q
  have hg : IsClosedEmbedding g :=
    hS.2.1.domRestrict.isClosedEmbedding hS.2.2.1.injective
  let inv : W.carrier → Plane × Plane := Function.invFunOn h fullHandle
  have hinv : ContinuousOn inv (range g) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have e : (range g).domRestrict inv = fun w => (hg.isEmbedding.toHomeomorph.symm w : Plane × Plane) := by
      funext w
      obtain ⟨q, hq⟩ := w.2
      have hw : hg.isEmbedding.toHomeomorph q = w := Subtype.ext hq
      rw [← hw, Homeomorph.symm_apply_apply]
      exact hS.2.2.1.leftInvOn_invFunOn q.2
    rw [e]
    exact continuous_subtype_val.comp (Homeomorph.continuous _)
  have hleft : ∀ q ∈ fullHandle, inv (h q) = q := fun q hq => hS.2.2.1.leftInvOn_invFunOn hq
  have hcover : ∀ w : W.carrier, w ∈ range c ∨ w ∈ range g := fun w => by
    rcases (hS.2.2.2.1.symm ▸ mem_univ w : w ∈ range c ∪ h '' fullHandle) with hw | ⟨q, hq, rfl⟩
    · exact Or.inl hw
    · exact Or.inr ⟨⟨q, hq⟩, rfl⟩
  -- on the intersection the move is trivial
  have hfix : ∀ q ∈ fullHandle, h q ∈ range c → ‖q.1‖ = 1 := fun q hq ⟨z, hz⟩ =>
    hS.2.2.2.2.2.1 z q hq hz
  let F : unitInterval × ↥(middleCompl h) → W.carrier := fun p =>
    if (p.2 : W.carrier) ∈ range c then (p.2 : W.carrier) else h (radialStep p.1 (inv p.2))
  have hval : ∀ (p : unitInterval × ↥(middleCompl h)) (q : Plane × Plane), q ∈ fullHandle →
      h q = p.2 → F p = h (radialStep p.1 q) ∧ q.1 ≠ 0 := fun p q hq hqp => by
    refine ⟨?_, fun h0 => p.2.2 ⟨q, ⟨mem_singleton_iff.2 h0, hq.2⟩, hqp⟩⟩
    show (if _ then _ else _) = _
    rw [← hqp, hleft q hq]
    split_ifs with hc
    · rw [radialStep_of_norm_eq_one _ (hfix q hq hc)]
    · rfl
  have hF : Continuous F := by
    let A₁ : Set (unitInterval × ↥(middleCompl h)) := (fun p => (p.2 : W.carrier)) ⁻¹' range c
    let A₂ : Set (unitInterval × ↥(middleCompl h)) := (fun p => (p.2 : W.carrier)) ⁻¹' range g
    have hp2 : Continuous fun p : unitInterval × ↥(middleCompl h) => (p.2 : W.carrier) :=
      continuous_subtype_val.comp continuous_snd
    have h1 : ContinuousOn F A₁ := hp2.continuousOn.congr fun p hp => if_pos hp
    have h2 : ContinuousOn F A₂ := by
      have hi : ContinuousOn (fun p : unitInterval × ↥(middleCompl h) => inv p.2) A₂ :=
        hinv.comp hp2.continuousOn fun p hp => hp
      have hne : ∀ p ∈ A₂, inv (p.2 : W.carrier) ∈ fullHandle ∧ (inv (p.2 : W.carrier)).1 ≠ 0 ∧
          F p = h (radialStep p.1 (inv p.2)) := fun p hp => by
        obtain ⟨q, hq⟩ := hp
        obtain ⟨e, h0⟩ := hval p q q.2 hq
        have : inv (p.2 : W.carrier) = q :=
          (congrArg inv (show (p.2 : W.carrier) = h q from hq.symm)).trans (hleft q q.2)
        rw [this]
        exact ⟨q.2, h0, e⟩
      have hrad : ContinuousOn (fun p : unitInterval × ↥(middleCompl h) =>
          radialStep p.1 (inv p.2)) A₂ := by
        have ht : ContinuousOn (fun p : unitInterval × ↥(middleCompl h) => (p.1 : ℝ)) A₂ :=
          (continuous_subtype_val.comp continuous_fst).continuousOn
        exact (((continuousOn_const.sub ht).add (ht.mul ((continuous_fst.comp_continuousOn hi).norm.inv₀
          fun p hp => (norm_pos_iff.2 (hne p hp).2.1).ne'))).smul
            (continuous_fst.comp_continuousOn hi)).prodMk (continuous_snd.comp_continuousOn hi)
      refine (hS.2.1.comp hrad fun p hp => ?_).congr fun p hp => (hne p hp).2.2
      exact (radialStep_mem p.1 (hne p hp).1 (hne p hp).2.1).1
    have hU : A₁ ∪ A₂ = univ := eq_univ_of_forall fun p => hcover p.2
    exact continuousOn_univ.1 (hU ▸ h1.union_of_isClosed h2
      (hS.1.isClosed_range.preimage hp2) (hg.isClosed_range.preimage hp2))
  have hmem : ∀ p, F p ∈ middleCompl h := fun p => by
    by_cases hc : (p.2 : W.carrier) ∈ range c
    · rw [show F p = p.2 from if_pos hc]
      exact p.2.2
    · obtain ⟨q, hq⟩ := (hcover p.2).resolve_left hc
      obtain ⟨e, h0⟩ := hval p q q.2 hq
      rw [e]
      exact handle_mem_middleCompl hS (radialStep_mem p.1 q.2 h0).1 (radialStep_mem p.1 q.2 h0).2
  refine ⟨⟨fun p => ⟨F p, hmem p⟩, hF.subtype_mk _⟩, fun p => Subtype.ext ?_,
    fun t p hp => Subtype.ext (if_pos hp), fun p => ?_⟩
  · show F (0, p) = p
    by_cases hc : (p : W.carrier) ∈ range c
    · exact if_pos hc
    · obtain ⟨q, hq⟩ := (hcover p).resolve_left hc
      rw [(hval (0, p) q q.2 hq).1, show (((0 : unitInterval) : ℝ)) = 0 from rfl, radialStep_zero]
      exact hq
  · show F (1, p) ∈ range c
    by_cases hc : (p : W.carrier) ∈ range c
    · rwa [show F (1, p) = p from if_pos hc]
    · obtain ⟨q, hq⟩ := (hcover p).resolve_left hc
      obtain ⟨e, h0⟩ := hval (1, p) q q.2 hq
      rw [e]
      have hn : ‖(radialStep ((1 : unitInterval) : ℝ) q).1‖ = 1 := by
        rw [norm_radialStep 1 h0]; simp
      exact ⟨_, (apply_attach hS ⟨_, mem_sphere_zero_iff_norm.2 hn⟩ ⟨_, q.2.2⟩).symm⟩

/-- **Concentration on the middle disc.**  A two-cocycle which vanishes on the incoming end
differs by a coboundary from a cocycle which vanishes off the middle disc of the handle. -/
theorem exists_vanishing_off_middleDisc (hS : S.IsTraceWith N.orientation W.orientation
    (Sum.elim W.inEnd W.outEnd) c h) {x : singularCochain W.carrier A 2}
    (hx : singularCoboundary R W.carrier A 2 x = 0) (hxM : IsVanishingOn x (range W.inEnd)) :
    ∃ (w₂ : singularCochain W.carrier A 2) (η : singularCochain W.carrier A 1),
      singularCoboundary R W.carrier A 2 w₂ = 0 ∧ IsVanishingOn w₂ (middleCompl h) ∧
      x = w₂ + singularCoboundary R W.carrier A 1 η := by
  obtain ⟨H, hH0, hHc, hH1⟩ := exists_deformation hS
  let Z := middleCompl h
  let j : C(↥Z, W.carrier) := (ContinuousMap.id W.carrier).restrict Z
  let T : Set ↥Z := (fun p : ↥Z => (p : W.carrier)) ⁻¹' range W.inEnd
  have hT : ∀ p ∈ T, (p : W.carrier) ∈ range c := by
    rintro p ⟨y, hy⟩
    exact ⟨_, (inEnd_eq hS y).symm.trans hy⟩
  have hκ : singularCochainMap R A 2 j x ∈ relativeCocycles R ↥Z A T 2 := by
    refine mem_relativeCocycles_iff.2 ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, ?_⟩
    · rw [singularCochainMap_apply]
      exact hxM _ hσ
    · rw [← singularCochainMap_singularCoboundary R A 2 j x, hx, map_zero]
  -- the retraction goes through the cylinder
  let κ : relativeCohomology R ↥Z A T 2 := Submodule.Quotient.mk ⟨_, hκ⟩
  let e := hS.1.isEmbedding.toHomeomorph
  let r : C(↥Z, M.carrier × unitInterval) :=
    ⟨fun p => e.symm ⟨H (1, p), hH1 p⟩, e.symm.continuous.comp ((continuous_subtype_val.comp
      (H.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _)⟩
  have hr : ∀ p, c (r p) = H (1, p) := fun p =>
    congrArg Subtype.val (e.apply_symm_apply ⟨H (1, p), hH1 p⟩)
  let ι : C(M.carrier × unitInterval, ↥Z) :=
    ⟨fun z => ⟨c z, range_subset_middleCompl hS ⟨z, rfl⟩⟩, hS.1.continuous.subtype_mk _⟩
  have hrT : MapsTo r T (univ ×ˢ {0}) := by
    rintro p ⟨y, hy⟩
    refine ⟨mem_univ _, ?_⟩
    have h1 : c (r p) = c (y, 0) := by
      rw [hr, congrArg Subtype.val (hHc 1 p (hT p ⟨y, hy⟩))]
      exact hy.symm.trans (inEnd_eq hS y)
    rw [hS.1.injective h1]
    rfl
  have hιT : MapsTo ι (univ ×ˢ {0}) T := by
    rintro ⟨y, s⟩ ⟨-, hs⟩
    rw [mem_singleton_iff] at hs
    subst hs
    exact ⟨y, inEnd_eq hS y⟩
  have hid : MapsTo (ContinuousMap.id ↥Z) T T := fun _ hp => hp
  have hhom := relativeCohomology.map_eq_of_homotopy R A 2 (f := ContinuousMap.id ↥Z)
    (g := ι.comp r) hid (hιT.comp hrT) H (fun p => hH0 p) (fun p => Subtype.ext (hr p).symm)
    (fun t p hp => by rw [hHc t p (hT p hp)]; exact hp)
  have hκ0 : κ = 0 := by
    have h1 := LinearMap.congr_fun hhom κ
    rw [relativeCohomology.map_id, LinearMap.id_apply,
      relativeCohomology.map_comp R A 2 ι r hιT hrT, LinearMap.comp_apply,
      @Subsingleton.elim _ (subsingleton_cylinder R A 2)
        (relativeCohomology.map R A 2 ι hιT κ) 0, map_zero] at h1
    exact h1
  obtain ⟨ζ, -, hζ⟩ := mem_relativeCoboundaries_succ_iff.1
    ((relativeCohomology.mk_eq_zero_iff _).1 hκ0)
  set η := singularCochainExtend R A 1 j ζ
  refine ⟨x - singularCoboundary R W.carrier A 1 η, η, ?_, ?_, (sub_add_cancel _ _).symm⟩
  · rw [map_sub, hx, singularCoboundary_sq_apply, sub_zero]
  · refine (mem_relativeCochains_iff_forall (R := R)).1 ?_
    rw [mem_relativeCochains_iff_restrict_eq_zero, map_sub,
      singularCochainMap_singularCoboundary R A 1 j η,
      singularCochainMap_singularCochainExtend 1 j Subtype.val_injective, hζ]
    exact sub_self _

/-- **The handle is acyclic.**  A two-cocycle which vanishes at some point of the handle is a
coboundary on the handle. -/
theorem exists_primitive_handle (hS : S.IsTraceWith N.orientation W.orientation
    (Sum.elim W.inEnd W.outEnd) c h) {x : singularCochain W.carrier A 2}
    (hx : singularCoboundary R W.carrier A 2 x = 0) (q₀ : ↥fullHandle)
    (hx0 : IsVanishingOn x {h q₀}) :
    ∃ θ : singularCochain ↥fullHandle A 1,
      singularCoboundary R ↥fullHandle A 1 θ = singularCochainMap R A 2 (fullHandleMap hS) x := by
  have hC : Convex ℝ fullHandle := (convex_closedBall _ _).prod (convex_closedBall _ _)
  have : Subsingleton (relativeCohomology R ↥fullHandle A ({q₀} : Set ↥fullHandle) 2) := by
    refine relativeCohomology.subsingleton_of_homotopy R A 2
      ⟨fun p => ⟨(1 - (p.1 : ℝ)) • (p.2 : Plane × Plane) + (p.1 : ℝ) • (q₀ : Plane × Plane),
        hC p.2.2 q₀.2 (unitInterval.one_minus_nonneg _) p.1.2.1 (by ring)⟩,
        Continuous.subtype_mk (((continuous_const.sub (continuous_subtype_val.comp
          continuous_fst)).smul (continuous_subtype_val.comp continuous_snd)).add
          ((continuous_subtype_val.comp continuous_fst).smul continuous_const)) _⟩
      (fun p => Subtype.ext (by simp)) (fun t p hp => ?_) fun p => Subtype.ext (by simp)
    rw [mem_singleton_iff] at hp
    subst hp
    exact Subtype.ext (by simp [← add_smul])
  have hφ : singularCochainMap R A 2 (fullHandleMap hS) x ∈
      relativeCocycles R ↥fullHandle A ({q₀} : Set ↥fullHandle) 2 := by
    refine mem_relativeCocycles_iff.2 ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, ?_⟩
    · rw [singularCochainMap_apply]
      refine hx0 _ fun s => ?_
      show h (SingularSimplex.toMap σ s : ↥fullHandle) ∈ ({h q₀} : Set W.carrier)
      rw [mem_singleton_iff.1 (hσ s)]
      rfl
    · rw [← singularCochainMap_singularCoboundary R A 2 (fullHandleMap hS) x, hx, map_zero]
  obtain ⟨θ, -, hθ⟩ := mem_relativeCoboundaries_succ_iff.1
    (mem_relativeCoboundaries_of_subsingleton hφ)
  exact ⟨θ, hθ⟩

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.TraceSquare

end
