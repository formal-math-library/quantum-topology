/-
The weight of a spin bordism acts on the maps of a symmetric monoidal functor by scalars.
-/
import Canon.Bordism.SpinBordism
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.SpinTQFT.Rigid.PushEmbedding
import Canon.Lemmas.SpinTQFT.Rigid.Relative

/-!
# Weights act by scalars

Let vector spaces and linear maps be assigned to spin surfaces and spin bordisms with Walker's
extension data, so that the empty surface has a line, a cylinder over it gives the identity and
disjoint unions go to tensor products.  Then a change of the weight of a spin bordism multiplies
its map by a nonzero scalar: the disjoint union of `(W, n)` with the empty cylinder of weight `m`
is that of `(W, n + m)` with the empty cylinder of weight `0`.

## Main results

* `FurtherTheory.SpinWeight.exists_isSum`, `FurtherTheory.SpinWeight.exists_sum`: disjoint unions of
  spin surfaces and of spin bordisms exist.
* `FurtherTheory.SpinWeight.exists_map_eq_smul`: weights act by nonzero scalars.
-/

open scoped Manifold ContDiff TensorProduct
open Manifold Manifold.OrientedFrameBundle BordismB Set

noncomputable section

namespace FurtherTheory.SpinWeight

section Ends

variable {m : ℕ} {M N M' N' P Q : ClosedOrientedManifold m} {W : BordismB M N} {X : BordismB M' N'}
  {c : EuclideanHalfSpace 1 × P.carrier → W.carrier}
  {d : EuclideanHalfSpace 1 × Q.carrier → X.carrier} {j : W.carrier → X.carrier}
  {i : P.carrier → Q.carrier}

/-- A frame of an end of a bordism is carried to a frame of an end of a bordism that contains it,
if the end contains the end. -/
theorem isEndFrame_push (hj : W.orientation.Preserves X.orientation j)
    (hi : P.orientation.Preserves Q.orientation i)
    (hjd : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) 1 j) (hid : ContMDiff (𝓡 m) (𝓡 m) 1 i)
    (hc : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) 1 c)
    (hd : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) 1 d)
    (h : ∀ t x, j (c (t, x)) = d (t, i x)) {s : ℝ} {p : OrientedFrameBundle P.orientation}
    {a : OrientedFrameBundle W.orientation} (ha : W.IsEndFrame c s p a) :
    X.IsEndFrame d s (push hi hid p) (push hj hjd a) := by
  refine ⟨(congrArg j ha.1).trans (h _ _), ?_, fun k => ?_⟩
  · refine (congrArg (tangentMap (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j) ha.2.1).trans
      ((tangentMap_comp_at (g := j) (f := fun t => c (t, p.1.1)) _
        (hjd.mdifferentiable (by simp) _) ((hc.mdifferentiable (by simp) _).comp _
          (mdifferentiableAt_id.prodMk mdifferentiableAt_const))).symm.trans ?_)
    exact congrArg (fun g => tangentMap (𝓡∂ 1) (𝓡∂ (m + 1)) g _) (funext fun t => h t p.1.1)
  · refine (congrArg (tangentMap (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j) (ha.2.2 k)).trans
      ((tangentMap_comp_at (g := j) (f := fun x => c (halfLineMk 0, x)) _
        (hjd.mdifferentiable (by simp) _) ((hc.mdifferentiable (by simp) _).comp _
          (mdifferentiableAt_const.prodMk mdifferentiableAt_id))).symm.trans ?_)
    refine (congrArg (fun g => tangentMap (𝓡 m) (𝓡∂ (m + 1)) g _)
      (funext fun x => h (halfLineMk 0) x)).trans ?_
    exact tangentMap_comp_at (g := fun y => d (halfLineMk 0, y)) (f := i) _
      ((hd.mdifferentiable (by simp) _).comp _ (mdifferentiableAt_const.prodMk mdifferentiableAt_id))
      (hid.mdifferentiable (by simp) _)

/-- An exact pull-back has the transports of the frames carried along. -/
theorem toFun_map_push (hi : P.orientation.Preserves Q.orientation i)
    (hid : ContMDiff (𝓡 m) (𝓡 m) 1 i) {σ : RigidSpinStructure P.orientation}
    {ρ : RigidSpinStructure Q.orientation} (h : σ.IsPullback i ρ univ)
    {p₁ p₂ : OrientedFrameBundle P.orientation} (δ : Path p₁ p₂) :
    ρ.toFun (δ.map (push hi hid).continuous) = σ.toFun δ := by
  obtain ⟨k, hk, e⟩ := (RigidSpinStructure.isPullback_iff hi hid).1 h
  rw [← σ.transport_toFun, e, PathTransport.gauge_toFun, hk _ trivial, hk _ trivial, inv_one,
    one_mul, mul_one]
  rfl

/-- A bordism with spin structures of it and of one of its ends lies in a larger bordism, whose
end contains the end as an open and closed part.  If the structures come from those of the larger
bordism and its end and one is the restriction of the other, so it is there over this part. -/
theorem exists_path_push (hj : W.orientation.Preserves X.orientation j)
    (hi : P.orientation.Preserves Q.orientation i)
    (hjd : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) 1 j) (hid : ContMDiff (𝓡 m) (𝓡 m) 1 i)
    (hc : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) 1 c)
    (hd : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) 1 d)
    (h : ∀ t x, j (c (t, x)) = d (t, i x)) (he : Topology.IsEmbedding i) (hcl : IsClopen (range i))
    {s : ℝ} {q : RigidSpinStructure X.orientation} {ρ : RigidSpinStructure Q.orientation}
    {σ : RigidSpinStructure P.orientation} (hρ : σ.IsPullback i ρ univ)
    (hr : W.IsSpinRestriction c s (RigidSpinStructure.comap hj hjd q) σ)
    {p₁ p₂ : OrientedFrameBundle Q.orientation} (γ : Path p₁ p₂) (hp : proj p₁ ∈ range i) :
    ∃ (p₁' p₂' : OrientedFrameBundle X.orientation) (γ' : Path p₁' p₂'),
      (∀ t, X.IsEndFrame d s (γ t) (γ' t)) ∧ q.toFun γ' = ρ.toFun γ := by
  have hmem : ∀ t, γ t ∈ range (push hi hid) := fun t => by
    rw [range_push]
    exact ((hcl.preimage (proj.continuous.comp γ.continuous)).eq_univ
      ⟨0, show proj (γ 0) ∈ range i from γ.source.symm ▸ hp⟩).symm.subset (mem_univ t)
  let l := γ.toContinuousMap.liftOfEmbedding (isEmbedding_push hi hid he) hmem
  have hl : ∀ t, push hi hid (l t) = γ t := fun t => ContinuousMap.apply_liftOfEmbedding _ _ _ t
  let δ : Path (l 0) (l 1) := ⟨l, rfl, rfl⟩
  obtain ⟨a, b, γ', hγ', hv⟩ := hr _ _ δ
  refine ⟨_, _, γ'.map (push hj hjd).continuous,
    fun t => hl t ▸ isEndFrame_push hj hi hjd hid hc hd h (hγ' t), hv.trans ?_⟩
  rw [← toFun_map_push hi hid hρ δ]
  exact ρ.transport.toFun_congr _ γ hl

end Ends

variable {S S' T T' : ExtendedSpinSurface}

/-- A disjoint union of two spin surfaces exists. -/
theorem exists_isSum (S S' : ExtendedSpinSurface) : ∃ σ, SpinSurface.IsSum S S' σ := by
  obtain ⟨σ, ⟨h, h'⟩, -⟩ := existsUnique_comap_of_disjoint
    (Manifold.Orientation.preserves_inl S.toExtendedSurface.surface.orientation
      S'.toExtendedSurface.surface.orientation)
    (Manifold.Orientation.preserves_inr S.toExtendedSurface.surface.orientation
      S'.toExtendedSurface.surface.orientation)
    ContMDiff.inl ContMDiff.inr .inl .inr range_inl_union_range_inr range_inl_inter_range_inr
    S.spin S'.spin
  exact ⟨σ, h ▸ RigidSpinStructure.isPullback_comap _ _ _,
    h' ▸ RigidSpinStructure.isPullback_comap _ _ _⟩

/-- A disjoint union of two spin bordisms exists. -/
theorem exists_sum (W : ExtendedSpinBordism S T) (W' : ExtendedSpinBordism S' T') {σ₀ σ₁}
    (h₀ : SpinSurface.IsSum S S' σ₀) (h₁ : SpinSurface.IsSum T T' σ₁) :
    ∃ q : RigidSpinStructure
        (W.toExtendedBordismB.sum W'.toExtendedBordismB).toBordismB.orientation,
      (W.toExtendedBordismB.sum W'.toExtendedBordismB).toBordismB.IsSpinRestriction
          (W.toExtendedBordismB.sum W'.toExtendedBordismB).toBordismB.inCollar 1 q σ₀ ∧
        (W.toExtendedBordismB.sum W'.toExtendedBordismB).toBordismB.IsSpinRestriction
          (W.toExtendedBordismB.sum W'.toExtendedBordismB).toBordismB.outCollar (-1) q σ₁ ∧
        W.spin.IsPullback
          (M' := (W.toExtendedBordismB.sum W'.toExtendedBordismB).toBordismB.carrier)
          Sum.inl q W.toExtendedBordismB.toBordismB.endFrames ∧
        W'.spin.IsPullback
          (M' := (W.toExtendedBordismB.sum W'.toExtendedBordismB).toBordismB.carrier)
          Sum.inr q W'.toExtendedBordismB.toBordismB.endFrames := by
  obtain ⟨⟨E, n⟩, r, hin, hout⟩ := W
  obtain ⟨⟨E', n'⟩, r', hin', hout'⟩ := W'
  have hl := Manifold.Orientation.preserves_inl E.orientation E'.orientation
  have hr := Manifold.Orientation.preserves_inr E.orientation E'.orientation
  obtain ⟨q, ⟨rfl, rfl⟩, -⟩ := existsUnique_comap_of_disjoint hl hr ContMDiff.inl ContMDiff.inr
    .inl .inr range_inl_union_range_inr range_inl_inter_range_inr r r'
  refine ⟨q, fun p₁ p₂ γ => ?_, fun p₁ p₂ γ => ?_,
    (RigidSpinStructure.isPullback_comap hl ContMDiff.inl q).mono (subset_univ _),
    (RigidSpinStructure.isPullback_comap hr ContMDiff.inr q).mono (subset_univ _)⟩
  · have hd : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) 1 (E.sum E').inCollar :=
      (E.sum E').isLocalDiffeomorph_inCollar.contMDiff.of_le (by simp)
    rcases range_inl_union_range_inr.symm.subset (mem_univ (proj p₁)) with hp | hp
    · exact exists_path_push hl (Manifold.Orientation.preserves_inl _ _) ContMDiff.inl
        ContMDiff.inl (E.isLocalDiffeomorph_inCollar.contMDiff.of_le (by simp)) hd
        (fun _ _ => rfl) .inl isClopen_range_inl h₀.1 hin γ hp
    · exact exists_path_push hr (Manifold.Orientation.preserves_inr _ _) ContMDiff.inr
        ContMDiff.inr (E'.isLocalDiffeomorph_inCollar.contMDiff.of_le (by simp)) hd
        (fun _ _ => rfl) .inr isClopen_range_inr h₀.2 hin' γ hp
  · have hd : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) 1 (E.sum E').outCollar :=
      (E.sum E').isLocalDiffeomorph_outCollar.contMDiff.of_le (by simp)
    rcases range_inl_union_range_inr.symm.subset (mem_univ (proj p₁)) with hp | hp
    · exact exists_path_push hl (Manifold.Orientation.preserves_inl _ _) ContMDiff.inl
        ContMDiff.inl (E.isLocalDiffeomorph_outCollar.contMDiff.of_le (by simp)) hd
        (fun _ _ => rfl) .inl isClopen_range_inl h₁.1 hout γ hp
    · exact exists_path_push hr (Manifold.Orientation.preserves_inr _ _) ContMDiff.inr
        ContMDiff.inr (E'.isLocalDiffeomorph_outCollar.contMDiff.of_le (by simp)) hd
        (fun _ _ => rfl) .inr isClopen_range_inr h₁.2 hout' γ hp

/-- **Weights act by nonzero scalars.** -/
theorem exists_map_eq_smul {space : ExtendedSpinSurface → Type} [∀ S, AddCommGroup (space S)]
    [∀ S, Module ℂ (space S)]
    {map : ∀ {S S' : ExtendedSpinSurface}, ExtendedSpinBordism S S' → (space S →ₗ[ℂ] space S')}
    {tensor : ∀ (S S' : ExtendedSpinSurface) (σ : RigidSpinStructure
      (S.toExtendedSurface.sum S'.toExtendedSurface).surface.orientation),
      SpinSurface.IsSum S S' σ → space S ⊗[ℂ] space S' ≃ₗ[ℂ]
        space ⟨S.toExtendedSurface.sum S'.toExtendedSurface, σ⟩}
    (unit : space ExtendedSpinSurface.empty ≃ₗ[ℂ] ℂ)
    (map_cylinder : ∀ S : ExtendedSpinSurface,
      ∃ W : ExtendedSpinBordism S S, W.IsCylinder ∧ map W = LinearMap.id)
    (map_sum : ∀ {S S' T T' : ExtendedSpinSurface} (W : ExtendedSpinBordism S T)
      (W' : ExtendedSpinBordism S' T') (σ₀ : RigidSpinStructure
        (S.toExtendedSurface.sum S'.toExtendedSurface).surface.orientation)
      (h₀ : SpinSurface.IsSum S S' σ₀) (σ₁ : RigidSpinStructure
        (T.toExtendedSurface.sum T'.toExtendedSurface).surface.orientation)
      (h₁ : SpinSurface.IsSum T T' σ₁) (q : RigidSpinStructure
        (W.toExtendedBordismB.sum W'.toExtendedBordismB).toBordismB.orientation) hin hout,
      W.spin.IsPullback
        (M' := (W.toExtendedBordismB.sum W'.toExtendedBordismB).toBordismB.carrier)
        Sum.inl q W.toExtendedBordismB.toBordismB.endFrames →
      W'.spin.IsPullback
        (M' := (W.toExtendedBordismB.sum W'.toExtendedBordismB).toBordismB.carrier)
        Sum.inr q W'.toExtendedBordismB.toBordismB.endFrames →
      ∀ (x : space S) (y : space S'),
        map (⟨W.toExtendedBordismB.sum W'.toExtendedBordismB, q, hin, hout⟩ :
            ExtendedSpinBordism ⟨_, σ₀⟩ ⟨_, σ₁⟩) (tensor S S' σ₀ h₀ (x ⊗ₜ[ℂ] y)) =
          tensor T T' σ₁ h₁ (map W x ⊗ₜ[ℂ] map W' y))
    (W : SpinBordism S.toSpinSurface T.toSpinSurface) (n n' : ℤ) :
    ∃ c : ℂ, c ≠ 0 ∧ map (ExtendedSpinBordism.ofSpinBordism W n') =
      c • map (ExtendedSpinBordism.ofSpinBordism W n) := by
  obtain ⟨E₀, hE₀, hid⟩ := map_cylinder ExtendedSpinSurface.empty
  let E : ℤ → ExtendedSpinBordism ExtendedSpinSurface.empty ExtendedSpinSurface.empty :=
    ExtendedSpinBordism.ofSpinBordism E₀.toSpinBordism
  let k : ℤ → ℂ := fun m => unit (map (E m) (unit.symm 1))
  have hk : ∀ m, map (E m) (unit.symm 1) = k m • unit.symm 1 := fun m => by
    rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
  have hk₀ : k 0 = 1 := by
    have : E 0 = E₀ := by
      obtain ⟨⟨_, _⟩, _, _, _⟩ := E₀
      cases hE₀.1
      rfl
    simp only [k]
    rw [this, hid, LinearMap.id_apply, LinearEquiv.apply_symm_apply]
  -- the two ways to spread a weight over a disjoint union with an empty cylinder
  have key : ∀ {S T : ExtendedSpinSurface} (W : SpinBordism S.toSpinSurface T.toSpinSurface)
      (n m : ℤ), map (ExtendedSpinBordism.ofSpinBordism W (n + m)) =
        k m • map (ExtendedSpinBordism.ofSpinBordism W n) := by
    intro S T W n m
    obtain ⟨σ₀, h₀⟩ := exists_isSum S ExtendedSpinSurface.empty
    obtain ⟨σ₁, h₁⟩ := exists_isSum T ExtendedSpinSurface.empty
    let F : ℤ → ExtendedSpinBordism S T := ExtendedSpinBordism.ofSpinBordism W
    obtain ⟨q, hin, hout, hl, hr⟩ := exists_sum (F n) (E m) h₀ h₁
    let U : ℤ → ExtendedSpinBordism ⟨_, σ₀⟩ ⟨_, σ₁⟩ := fun l =>
      ⟨⟨W.toBordismB.sum E₀.toExtendedBordismB.toBordismB, l⟩, q, hin, hout⟩
    refine LinearMap.ext fun x => ?_
    have a : map (U (n + m)) (tensor _ _ σ₀ h₀ (x ⊗ₜ[ℂ] unit.symm 1)) =
        tensor _ _ σ₁ h₁ (map (F n) x ⊗ₜ[ℂ] map (E m) (unit.symm 1)) :=
      map_sum (F n) (E m) σ₀ h₀ σ₁ h₁ q hin hout hl hr x _
    have b : map (U (n + m + 0)) (tensor _ _ σ₀ h₀ (x ⊗ₜ[ℂ] unit.symm 1)) =
        tensor _ _ σ₁ h₁ (map (F (n + m)) x ⊗ₜ[ℂ] map (E 0) (unit.symm 1)) :=
      map_sum (F (n + m)) (E 0) σ₀ h₀ σ₁ h₁ q hin hout hl hr x _
    rw [add_zero] at b
    rw [hk, TensorProduct.tmul_smul] at a
    rw [hk, hk₀, one_smul] at b
    have := congrArg (TensorProduct.rid ℂ (space T) ∘ TensorProduct.map LinearMap.id unit.toLinearMap)
      ((tensor _ _ σ₁ h₁).injective (b.symm.trans a))
    simpa [F] using this
  have hne : k (n' - n) ≠ 0 := fun h => by
    have := LinearMap.congr_fun (key E₀.toSpinBordism (n' - n) (-(n' - n))) (unit.symm 1)
    rw [add_neg_cancel] at this
    refine one_ne_zero (α := ℂ) (hk₀.symm.trans ((congrArg unit this).trans ?_))
    show unit (k (-(n' - n)) • map (E (n' - n)) (unit.symm 1)) = 0
    rw [hk, h, zero_smul, smul_zero, map_zero]
  exact ⟨_, hne, by rw [← key W n (n' - n), add_sub_cancel]⟩

end FurtherTheory.SpinWeight

end
