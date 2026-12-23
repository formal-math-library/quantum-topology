/-
Bordisms with fields and bordisms structured by a vector bundle.
-/
import Canon.Lemmas.Links2.Proofs.HigherBordism.Structured
import Canon.Published2.StructuredBordism.Map

/-!
# Bordisms with fields and bordisms structured by a vector bundle

The proofs use families of `n`-dimensional bordisms with a field of some kind: at each point a value
which is admissible for the tangent space.  When the values are classes of orthonormal frames of a
vector bundle `ζ` of rank `n` and of tangent vectors, these are the official bordisms structured by
`ζ`.  A map of values gives a map of the bordisms with fields; for the map of values that a bundle
map induces, this is the official change of the tangential structure.

## Main definitions

* `Published2.Links.HigherBordism.bundleClassMap`: the map of values given by a bundle map.

## Main results

* `Published2.Links.HigherBordism.strToFieldBord_agrees`: the bordisms with fields.
* `Published2.Links.HigherBordism.map_comp_strToFieldBord`: the maps of bordisms with fields.
-/

open Set CategoryTheory Opposite Simplicial Bundle Canon.Bordism HigherBord CobordismLow
open Canon (frameSMul)
open Published2.StructuredBordism (IsBundleMap)

noncomputable section

namespace Published2.Links.HigherBordism

variable {n : ℕ} {X X' : Type} {ζ : X → Type} [∀ x, NormedAddCommGroup (ζ x)]
  [∀ x, InnerProductSpace ℝ (ζ x)] {ζ' : X' → Type} [∀ x, NormedAddCommGroup (ζ' x)]
  [∀ x, InnerProductSpace ℝ (ζ' x)]

/-- The linear map on the fibre of an orthonormal frame which takes the frame to a given tuple of
vectors. -/
def frameHom (z : OrthonormalFrameB n ζ × (Fin n → Ambient n)) : ζ z.1.proj →ₗ[ℝ] Ambient n :=
  z.1.basis.toBasis.constr ℝ z.2

theorem frameHom_basis (z : OrthonormalFrameB n ζ × (Fin n → Ambient n)) (j : Fin n) :
    frameHom z (z.1.basis j) = z.2 j := by
  rw [frameHom, ← OrthonormalBasis.coe_toBasis, Module.Basis.constr_basis]

theorem frameHom_apply (z : OrthonormalFrameB n ζ × (Fin n → Ambient n)) (w : ζ z.1.proj) :
    frameHom z w = ∑ i, z.1.basis.toBasis.equivFun w i • z.2 i :=
  z.1.basis.toBasis.constr_apply_fintype ℝ z.2 w

/-- The linear map depends only on the class of the frame and the vectors. -/
theorem frameHom_smul (g : Matrix.orthogonalGroup (Fin n) ℝ) (u : OrthonormalFrameB n ζ)
    (v : Fin n → Ambient n) : frameHom (g • u, frameSMul g v) = frameHom (u, v) := by
  refine (g • u).basis.toBasis.ext fun j => ?_
  rw [OrthonormalBasis.coe_toBasis]
  refine (frameHom_basis (g • u, frameSMul g v) j).trans ?_
  have h : frameHom (u, v) (∑ i, (g : Matrix (Fin n) (Fin n) ℝ) j i • u.basis i) =
      frameSMul g v j := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, frameHom_basis]
  exact h.symm.trans (congrArg (frameHom (u, v)) (rotateBasis_apply g u.basis j).symm)

/-- The class of an orthonormal frame and its image under a linear map is the same for all frames
of the fibre. -/
theorem mk_frame_eq {x : X} (L : ζ x →ₗ[ℝ] Ambient n) (b b' : OrthonormalBasis (Fin n) ℝ (ζ x)) :
    (Quotient.mk _ (OrthonormalFrameB.mk x b, fun j => L (b j)) : FrameClass n ζ) =
      Quotient.mk _ (OrthonormalFrameB.mk x b', fun j => L (b' j)) :=
  Quotient.sound ⟨frameMatrix b b',
    congrArg (OrthonormalFrameB.mk x) (rotateBasis_frameMatrix b b'), funext fun j => by
      show ∑ i, (frameMatrix b b' : Matrix (Fin n) (Fin n) ℝ) j i • L (b i) = L (b' j)
      conv_rhs => rw [← rotateBasis_frameMatrix b b', rotateBasis_apply]
      simp⟩

/-- The same for the frames of the image of a linear isomorphism, described in two ways. -/
theorem mk_image_eq {V : Type} [AddCommGroup V] [Module ℝ V] {x x' : X} {e : V ≃ₗ[ℝ] ζ x}
    {e' : V ≃ₗ[ℝ] ζ x'} (h : ∀ v, (⟨x, e v⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) ζ) = ⟨x', e' v⟩)
    (L : V →ₗ[ℝ] Ambient n) (b : OrthonormalBasis (Fin n) ℝ (ζ x))
    (b' : OrthonormalBasis (Fin n) ℝ (ζ x')) :
    (Quotient.mk _ (OrthonormalFrameB.mk x b, fun j => L (e.symm (b j))) : FrameClass n ζ) =
      Quotient.mk _ (OrthonormalFrameB.mk x' b', fun j => L (e'.symm (b' j))) := by
  obtain rfl : x = x' := congrArg TotalSpace.proj (h 0)
  obtain rfl : e = e' := LinearEquiv.ext fun v => TotalSpace.mk_inj.1 (h v)
  exact mk_frame_eq (L ∘ₗ e.symm.toLinearMap) b b'

variable [TopologicalSpace X] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) ζ)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) ζ] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) ζ]
  [TopologicalSpace X'] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) ζ')]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) ζ'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) ζ']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) ζ']
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin n)) ζ → TotalSpace (EuclideanSpace ℝ (Fin n)) ζ'}

/-- The effect of a bundle map on the class of an orthonormal frame `b` and its image `L ∘ b` under
a linear map: when the bundle map is `e` on the fibre, it gives the class of an orthonormal frame
`b'` of the image fibre and its image `L ∘ e⁻¹ ∘ b'`. -/
def classFun (hΦ : IsBundleMap Φ) : FrameClass n ζ → FrameClass n ζ' :=
  Quotient.lift (fun z => Quotient.mk _ (OrthonormalFrameB.mk (hΦ.2 z.1.proj).choose
      (nonempty_fibreBasis (n := n) (E := ζ') _).some, fun j =>
        frameHom z ((hΦ.2 z.1.proj).choose_spec.choose.symm
          ((nonempty_fibreBasis (n := n) (E := ζ') _).some j))))
    fun z z' ⟨g, h, h'⟩ => by
      obtain ⟨u, v⟩ := z
      obtain ⟨u', v'⟩ := z'
      obtain rfl : g • u = u' := h
      obtain rfl : frameSMul g v = v' := h'
      rw [frameHom_smul]
      rfl

omit [TopologicalSpace X] [FiberBundle (EuclideanSpace ℝ (Fin n)) ζ]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) ζ] in
/-- The effect of a bundle map on a class, computed with any frame of the image fibre. -/
theorem classFun_mk (hΦ : IsBundleMap Φ) (z : OrthonormalFrameB n ζ × (Fin n → Ambient n)) {y : X'}
    {e : ζ z.1.proj ≃ₗ[ℝ] ζ' y} (he : ∀ v, Φ ⟨z.1.proj, v⟩ = ⟨y, e v⟩)
    (b : OrthonormalBasis (Fin n) ℝ (ζ' y)) :
    classFun hΦ (Quotient.mk _ z) =
      Quotient.mk _ (OrthonormalFrameB.mk y b, fun j => frameHom z (e.symm (b j))) :=
  mk_image_eq (fun v => ((hΦ.2 z.1.proj).choose_spec.choose_spec v).symm.trans (he v)) _ _ b

/-- The effect of a bundle map on classes is continuous. -/
theorem continuous_classFun (hΦ : IsBundleMap Φ) : Continuous (classFun hΦ) := by
  have hq := (isOpenQuotientMap_class (n := n) (P := OrthonormalFrameB n ζ)).isQuotientMap
  refine hq.continuous_iff.2 (continuous_iff_continuousAt.2 fun z₀ => ?_)
  choose y e he using hΦ.2
  have hy : Continuous y := by
    rw [show y = fun x => (Φ (zeroSection (EuclideanSpace ℝ (Fin n)) ζ x)).proj from
      funext fun x => (congrArg TotalSpace.proj (he x 0)).symm]
    exact (FiberBundle.continuous_proj _ ζ').comp
      (hΦ.1.comp (Trivialization.continuous_zeroSection ℝ))
  have hp : Continuous fun z : OrthonormalFrameB n ζ × (Fin n → Ambient n) => y z.1.proj :=
    hy.comp (OrthonormalFrameB.continuous_proj.comp continuous_fst)
  obtain ⟨U, hU, hz₀, S, hS⟩ :=
    OrthonormalFrameB.exists_continuousOn_frames (n := n) (E := ζ') (y z₀.1.proj)
  let W : Set (OrthonormalFrameB n ζ × (Fin n → Ambient n)) := {z | y z.1.proj ∈ U}
  refine ContinuousOn.continuousAt (s := W) ?_ ((hU.preimage hp).mem_nhds hz₀)
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  have hpW : Continuous fun z : W => y z.1.1.proj := hp.comp continuous_subtype_val
  have hSW : ∀ j, Continuous fun z : W =>
      (⟨y z.1.1.proj, S (y z.1.1.proj) j⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) ζ') := fun j =>
    (hS j).comp_continuous hpW fun z => z.2
  refine Continuous.congr (f := fun z : W => Quotient.mk _ (OrthonormalFrameB.mk (y z.1.1.proj)
    (S (y z.1.1.proj)), fun j => frameHom z.1 ((e z.1.1.proj).symm (S (y z.1.1.proj) j)))) ?_
    fun z => (classFun_mk hΦ z.1 (he _) _).symm
  refine continuous_quotient_mk'.comp (Continuous.prodMk ?_ (continuous_pi fun j => ?_))
  · exact OrthonormalFrameB.isInducing_toProd.continuous_iff.2 (hpW.prodMk (continuous_pi hSW))
  · simp only [frameHom_apply]
    let T : ∀ z : W, ζ z.1.1.proj ≃ₗ[ℝ] (Fin n → ℝ) := fun z =>
      (e z.1.1.proj).trans (S (y z.1.1.proj)).toBasis.equivFun
    have ha : Continuous fun (z : W) i =>
        z.1.1.basis.toBasis.equivFun ((e z.1.1.proj).symm (S (y z.1.1.proj) j)) i := by
      refine continuous_coordinates (fun z i => T z (z.1.1.basis i)) ?_ (fun z => ?_)
        (fun _ => Pi.single j 1) continuous_const _ fun z => ?_
      · refine continuous_pi fun i => continuous_pi fun k => ?_
        have h : Continuous fun z : W => (⟨y z.1.1.proj, e z.1.1.proj (z.1.1.basis i)⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin n)) ζ') :=
          (hΦ.1.comp ((OrthonormalFrameB.continuous_basis_apply i).comp
            (continuous_fst.comp continuous_subtype_val))).congr fun z => he _ _
        exact ((hSW k).inner_bundle h).congr fun z =>
          ((S (y z.1.1.proj)).repr_apply_apply _ k).symm
      · have h := z.1.1.basis.toBasis.linearIndependent.map' (T z).toLinearMap (T z).ker
        rwa [OrthonormalBasis.coe_toBasis] at h
      · show ∑ i, _ • T z (z.1.1.basis i) = _
        simp only [← map_smul, ← map_sum]
        have h := z.1.1.basis.toBasis.sum_equivFun ((e z.1.1.proj).symm (S (y z.1.1.proj) j))
        rw [OrthonormalBasis.coe_toBasis] at h
        rw [h]
        show (S (y z.1.1.proj)).toBasis.equivFun (e _ ((e _).symm _)) = _
        rw [LinearEquiv.apply_symm_apply, ← OrthonormalBasis.coe_toBasis]
        exact funext fun k => by
          rw [Module.Basis.equivFun_self, Pi.single_apply]
          exact if_congr eq_comm rfl rfl
    exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp ha).smul
      ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val))

/-- A bundle map keeps the classes of frames admissible. -/
theorem isAdmissible_classFun (hΦ : IsBundleMap Φ) (W : Submodule ℝ (Ambient n))
    (c : FrameClass n ζ) (hc : (structureClassType n (OrthonormalFrameB n ζ)).IsAdmissible W c) :
    (structureClassType n (OrthonormalFrameB n ζ')).IsAdmissible W (classFun hΦ c) := by
  induction c using Quotient.inductionOn with | _ z =>
  obtain ⟨hli, hspan⟩ := hc z.1 z.2 rfl
  obtain ⟨y, e, he⟩ := hΦ.2 z.1.proj
  obtain ⟨b⟩ := nonempty_fibreBasis (n := n) (E := ζ') y
  rw [classFun_mk hΦ z he b]
  intro u' v' h
  obtain ⟨g, -, rfl⟩ := Quotient.exact h
  let L : ζ' y →ₗ[ℝ] Ambient n := frameHom z ∘ₗ e.symm.toLinearMap
  have hz : z.2 = frameHom z ∘ z.1.basis.toBasis := funext fun j => by
    rw [Function.comp_apply, OrthonormalBasis.coe_toBasis, frameHom_basis]
  have hker : LinearMap.ker (frameHom z) = ⊥ := LinearMap.ker_eq_bot'.2 fun w hw => by
    rw [frameHom_apply] at hw
    exact z.1.basis.toBasis.equivFun.map_eq_zero_iff.1
      (funext (Fintype.linearIndependent_iff.1 hli _ hw))
  have hv : frameSMul g (fun j => frameHom z (e.symm (b j))) = L ∘ (rotateBasis g b).toBasis :=
    funext fun j => by
      rw [Function.comp_apply, OrthonormalBasis.coe_toBasis, rotateBasis_apply, map_sum]
      exact Finset.sum_congr rfl fun i _ => (map_smul L _ _).symm
  rw [hv]
  refine ⟨(rotateBasis g b).toBasis.linearIndependent.map' L ?_, ?_⟩
  · rw [LinearMap.ker_comp, hker, Submodule.comap_bot, LinearEquiv.ker]
  · rw [range_comp, ← Submodule.map_span, Module.Basis.span_eq, Submodule.map_top,
      LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, ← hspan, hz, range_comp,
      ← Submodule.map_span, Module.Basis.span_eq, Submodule.map_top]

/-- The continuous map of the classes of frames and vectors given by a bundle map, as a map of the
values of fields. -/
def bundleClassMap (hΦ : IsBundleMap Φ) : C((structureClassType n (OrthonormalFrameB n ζ)).Value,
    (structureClassType n (OrthonormalFrameB n ζ')).Value) :=
  ⟨classFun hΦ, continuous_classFun hΦ⟩

variable [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) ζ]

/-- **Bordisms with fields.** Let `ζ` be a vector bundle of rank `n` with inner product. The
bordisms of the proofs with fields of classes of orthonormal frames of `ζ` and tangent vectors are
the official bordisms structured by `ζ`: for all numbers of labels and of intervals, the natural map
from the official space is a bijection on the bordisms without parameters, and a weak
equivalence. -/
theorem strToFieldBord_agrees (d : HigherCat.SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) :
    Function.Bijective (((strToFieldBord ζ).app d).app (op ⦋0⦌)) ∧
      HigherCat.IsWeakEquivalence ((strToFieldBord ζ).app d) :=
  ⟨strToFields_bijective d.1 _, isWeakEquivalence_strToFieldBord d⟩

/-- When the graphs of a tuple are the images of those of another one under a bundle map, so are its
classes. -/
theorem classAt_eq_classFun (hΦ : IsBundleMap Φ) {l m : ℕ} {k : Fin n → ℕ}
    {p : StableStrTuple (EuclideanSpace ℝ (Fin n)) ζ n n m k l}
    {p' : StableStrTuple (EuclideanSpace ℝ (Fin n)) ζ' n n m k l}
    (hp : ∀ β, p'.1.2 β = GraphInf.post (fun q => Φ q.2) '' p.1.2 β)
    (q : p.forget.toFamily.total) (q' : p'.forget.toFamily.total) (h : q.1 = q'.1) :
    classAt p' q' = classFun hΦ (classAt p q) := by
  obtain ⟨z, β, hz⟩ := exists_isRepAt p q.2
  obtain ⟨y, e, he⟩ := hΦ.2 z.1.proj
  obtain ⟨b⟩ := nonempty_fibreBasis (n := n) (E := ζ') y
  rw [classAt_eq_of_isRepAt q ⟨β, hz⟩, classFun_mk hΦ z he b]
  refine classAt_eq_of_isRepAt q' ⟨β, fun c => (hp β).symm ▸ ?_⟩
  refine ⟨_, hz (z.1.basis.toBasis.equivFun (e.symm (∑ j, c j • b j))), ?_⟩
  have hb := z.1.basis.toBasis.sum_equivFun (e.symm (∑ j, c j • b j))
  rw [OrthonormalBasis.coe_toBasis] at hb
  refine Prod.ext (Prod.ext (congrArg FramedTuple.pointInf h) ?_) ?_
  · show ∑ i, _ • z.2 i = ∑ j, c j • frameHom z (e.symm (b j))
    rw [← frameHom_apply, map_sum, map_sum]
    simp only [map_smul]
  · show Φ ⟨z.1.proj, ∑ i, _ • z.1.basis i⟩ = _
    rw [hb, he, LinearEquiv.apply_symm_apply]
    rfl

/-- **Maps of bordisms with fields.** Let `Φ` be a bundle map from `ζ` to `ζ'`. The natural maps to
the bordisms with fields carry the official change of the tangential structure along `Φ` to the map
of the proofs which is induced by the map of values that `Φ` gives. -/
theorem map_comp_strToFieldBord (hΦ : IsBundleMap Φ) :
    Functor.uncurry.map (StructuredBordism.map hΦ n n) ≫ strToFieldBord ζ' =
      strToFieldBord ζ ≫ Opens.fieldBordMap (bundleClassMap hΦ) (isAdmissible_classFun hΦ) := by
  refine NatTrans.ext (funext fun d => SSet.hom_ext fun L =>
    ConcreteCategory.hom_ext _ _ fun p => ?_)
  refine StructuredFamily.eq_of_value_eq ?_ ?_
  · refine bordismFamily_toOfDim_injective ?_
    exact congrArg StablePBordTuple.toOfDim (Subtype.ext (Prod.ext rfl (funext fun β =>
      GraphInf.support_image_post _ _)))
  · exact fun q hq hq' => classAt_eq_classFun hΦ (fun β => rfl) _ _ rfl

end Published2.Links.HigherBordism

end
