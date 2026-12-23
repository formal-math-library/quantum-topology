/-
The skein of the disjoint sum of thickened surfaces is the tensor product of their skeins.
-/
import Canon.Lemmas.Homfly.DisjointUnion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The skein of a disjoint sum

The disjoint sum `M` of the thickened interiors of surfaces `F i` of the plane, which may overlap,
is the thickened interior of a surface `G`: press the plane into disjoint strips, one for each `i`.
The skein of `M` is the tensor product of the skeins of the summands, and the multilinear map of
skeins that embeddings `E i` give is the map that the one embedding of `M` induces, read on this
tensor product.

## Main results

* `Homfly.ClosedSkein.pushMap_comp`: the map of a composition.
* `Homfly.IsDisjointFamily.exists_glue`: embeddings of the pieces form one embedding.
* `Homfly.ClosedSkein.exists_disjointSum`: the map of skeins through the disjoint sum.
-/

noncomputable section

namespace Homfly

open Set Real
open scoped ContDiff TensorProduct Topology

variable {k : ℕ} {F : Fin k → Set ℂ} {F₀ F' G : Set ℂ} {R : Type*} [CommRing R]
  {E : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-! ### Compositions -/

/-- The linear map of skeins that one embedding gives. -/
def ClosedSkein.pushLinear {e : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (he : IsEmbeddingFamily (fun _ : Fin 1 => F₀) F' fun _ => e) (x v : Rˣ) (z : R) :
    ClosedSkein F₀ x v z →ₗ[R] ClosedSkein F' x v z :=
  (MultilinearMap.ofSubsingleton R _ _ (0 : Fin 1)).symm (pushMap he x v z)

/-- The map of a composition is the composition of the maps. -/
theorem ClosedSkein.pushMap_comp {e : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (he : IsEmbeddingFamily (fun _ : Fin 1 => F₀) F' fun _ => e) (hE : IsEmbeddingFamily F F₀ E)
    (x v : Rˣ) (z : R) (P : ∀ i, ClosedSkein (F i) x v z) :
    pushMap (he.comp hE) x v z P = pushMap he x v z fun _ => pushMap hE x v z P := by
  have : pushMap (he.comp hE) x v z =
      (pushLinear he x v z).compMultilinearMap (pushMap hE x v z) := by
    refine multilinear_ext fun D => ?_
    show _ = pushMap he x v z fun _ => pushMap hE x v z fun i => mk x v z (D i)
    rw [pushMap_mk, pushMap_mk, pushMap_mk he x v z fun _ => hE.push D]
    refine mk_eq_of_points_eq ?_
    refine (he.image_points_pushUnion hE D).symm.trans ?_
    exact ((he.points_pushUnion fun _ => (hE.push D).2).trans (iUnion_const _)).symm
  exact DFunLike.congr_fun this P

/-- Embeddings of the surfaces, followed by embeddings with disjoint images, form a family. -/
theorem IsEmbeddingFamily.comp_single {F₁ : Fin k → Set ℂ}
    {T : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hT : IsEmbeddingFamily F₁ F' T)
    (hE : ∀ i, IsEmbeddingFamily (fun _ : Fin 1 => F i) (F₁ i) fun _ => E i) :
    IsEmbeddingFamily F F' fun i => T i ∘ E i where
  contDiffOn i _ hp :=
    ((hT.contDiffAt i ((hE i).mapsTo 0 hp)).comp _ ((hE i).contDiffAt 0 hp)).contDiffWithinAt
  preservesAt i p hp := (hT.preservesAt i _ ((hE i).mapsTo 0 hp)).comp ((hE i).preservesAt 0 p hp)
    (hT.differentiableAt i ((hE i).mapsTo 0 hp)).mdifferentiableAt
    ((hE i).differentiableAt 0 hp).mdifferentiableAt
  eq_imp i j p hp q hq h := by
    obtain ⟨rfl, h'⟩ := hT.eq_imp i j _ ((hE i).mapsTo 0 hp) _ ((hE j).mapsTo 0 hq) h
    exact ⟨rfl, ((hE i).eq_imp 0 0 p hp q hq h').2⟩
  mapsTo i _ hp := hT.mapsTo i ((hE i).mapsTo 0 hp)

/-- The map of skeins through embeddings of the surfaces. -/
theorem ClosedSkein.pushMap_eq_compLinearMap {F₁ : Fin k → Set ℂ}
    {T S : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hT : IsEmbeddingFamily F₁ F' T) (hS : IsEmbeddingFamily F F' S)
    (hE : ∀ i, IsEmbeddingFamily (fun _ : Fin 1 => F i) (F₁ i) fun _ => E i)
    (h : ∀ i, EqOn (S i) (T i ∘ E i) (thickening (F i))) (x v : Rˣ) (z : R) :
    pushMap hS x v z = (pushMap hT x v z).compLinearMap fun i => pushLinear (hE i) x v z := by
  refine multilinear_ext fun D => ?_
  have e : (fun i => pushLinear (hE i) x v z (mk x v z (D i))) =
      fun i => mk x v z ((hE i).push fun _ => D i) := funext fun i => pushMap_mk (hE i) x v z _
  rw [MultilinearMap.compLinearMap_apply, e, pushMap_mk, pushMap_mk]
  exact mk_eq_of_points_eq (hT.points_eq_of_comp hS h hE D).symm

/-- An embedding that is the identity on the thickened surface gives the identity. -/
theorem ClosedSkein.pushLinear_of_eqOn_id {e : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (he : IsEmbeddingFamily (fun _ : Fin 1 => F₀) F₀ fun _ => e) (h : EqOn e id (thickening F₀))
    (x v : Rˣ) (z : R) : pushLinear he x v z = LinearMap.id := by
  refine linear_ext fun L => (pushMap_mk he x v z fun _ => L).trans (mk_eq_of_points_eq ?_)
  refine ((he.points_pushUnion fun _ => L.2).trans (iUnion_const _)).trans ?_
  refine (image_congr fun q hq => ?_).trans (image_id _)
  rw [pushPoints_congr (isOpen_thickening F₀) h (IsEmbeddingFamily.fst_mem_thickening L.2 hq),
    pushPoints_id]

/-! ### Embeddings of the pieces -/

/-- Embeddings of the pieces of a disjoint union with disjoint images form one embedding. -/
theorem IsDisjointFamily.exists_glue (h : IsDisjointFamily F) (hE : IsEmbeddingFamily F F' E) :
    ∃ e, IsEmbeddingFamily (fun _ : Fin 1 => ⋃ i, F i) F' (fun _ => e) ∧
      ∀ i, EqOn e (E i) (thickening (F i)) := by
  classical
  let e : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun p =>
    if hp : ∃ i, p ∈ thickening (F i) then E hp.choose p else 0
  have he : ∀ i, EqOn e (E i) (thickening (F i)) := by
    intro i p hp
    have hp' : ∃ i, p ∈ thickening (F i) := ⟨i, hp⟩
    have : hp'.choose = i :=
      h.eq_of_mem (h.mem_thickening.1 hp'.choose_spec) (h.mem_thickening.1 hp)
    simp only [e, dif_pos hp', this]
  have hev : ∀ {i p}, p ∈ thickening (F i) → e =ᶠ[𝓝 p] E i := fun {i _} hp =>
    (he i).eventuallyEq_of_mem ((isOpen_thickening (F i)).mem_nhds hp)
  refine ⟨e, ⟨fun _ p hp => ?_, fun _ p hp => ?_, fun _ _ p hp q hq hpq => ?_, fun _ p hp => ?_⟩,
    he⟩ <;> obtain ⟨i, hi⟩ := h.mem_thickening_iUnion.1 hp
  · exact ((hE.contDiffAt i hi).congr_of_eventuallyEq (hev hi)).contDiffWithinAt
  · exact (hE.preservesAt i p hi).congr_of_eventuallyEq (hev hi).symm
  · obtain ⟨j, hj⟩ := h.mem_thickening_iUnion.1 hq
    rw [he i hi, he j hj] at hpq
    exact ⟨Subsingleton.elim _ _, (hE.eq_imp i j p hi q hj hpq).2⟩
  · rw [he i hi]
    exact hE.mapsTo i hi

/-! ### The plane pressed into a strip -/

/-- The plane, thickened, is pressed into the strip of half-width `π / 2` about the line of the
points with first coordinate `c`. -/
def pressStrip (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[c + arctan (p 0), p 1, p 2]

/-- The strip is opened to the plane. -/
def openStrip (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[tan (p 0 - c), p 1, p 2]

/-- The picture of the interior of a subset of the plane in a strip. -/
def stripSet (c : ℝ) (F : Set ℂ) : Set ℂ :=
  {w | w.re - c ∈ Ioo (-(π / 2)) (π / 2) ∧ (⟨tan (w.re - c), w.im⟩ : ℂ) ∈ interior F}

/-- Coordinatewise increasing maps preserve the orientation. -/
theorem preservesAt_of_coordinates {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {g : Fin 3 → ℝ → ℝ} {g' : Fin 3 → ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (hf : ∀ q a, f q a = g a (q a)) (hg : ∀ a, HasDerivAt (g a) (g' a) (p a)) (h0 : ∀ a, 0 < g' a) :
    (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3) f p := by
  have hc : ∀ a, HasFDerivAt (fun q => f q a)
      (g' a • (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) p := by
    intro a
    simp only [hf]
    exact (hg a).comp_hasFDerivAt p
      (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hd : DifferentiableAt ℝ f p := differentiableAt_euclidean.2 fun a => (hc a).differentiableAt
  have hv : ∀ v a, fderiv ℝ f p v a = g' a * v a := by
    intro v a
    have h1 := ((hasFDerivWithinAt_euclidean (t := univ)).1
      hd.hasFDerivAt.hasFDerivWithinAt a).hasFDerivAt Filter.univ_mem
    simpa using congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) (h1.unique (hc a))
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
  have hM : ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix
      fun j => fderiv ℝ f p (EuclideanSpace.single j (1 : ℝ))) = Matrix.diagonal g' := by
    ext i j
    rw [Module.Basis.toMatrix_apply]
    simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    rw [hv, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [Module.Basis.det_apply, hM, Matrix.det_diagonal]
  exact Finset.prod_pos fun a _ => h0 a

/-- The picture in a strip is open. -/
theorem isOpen_stripSet (c : ℝ) (F : Set ℂ) : IsOpen (stripSet c F) := by
  have hU : IsOpen {w : ℂ | w.re - c ∈ Ioo (-(π / 2)) (π / 2)} :=
    isOpen_Ioo.preimage (by fun_prop : Continuous fun w : ℂ => w.re - c)
  have hr : ContinuousOn (fun w : ℂ => (⟨tan (w.re - c), w.im⟩ : ℂ))
      {w : ℂ | w.re - c ∈ Ioo (-(π / 2)) (π / 2)} := by
    refine Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
      (f := fun w : ℂ => (tan (w.re - c), w.im)) (ContinuousOn.prodMk ?_ (by fun_prop))
    exact continuousOn_tan_Ioo.comp (by fun_prop : Continuous fun w : ℂ => w.re - c).continuousOn
      fun w hw => hw
  exact hr.isOpen_inter_preimage hU isOpen_interior

/-- The points over the picture in a strip are those that go over the surface when it is opened. -/
theorem mem_thickening_stripSet {c : ℝ} {F : Set ℂ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ thickening (stripSet c F) ↔
      p 0 - c ∈ Ioo (-(π / 2)) (π / 2) ∧ openStrip c p ∈ thickening F := by
  show shadow p ∈ interior (stripSet c F) ↔ _
  rw [(isOpen_stripSet c F).interior_eq]
  simp [stripSet, shadow, thickening, openStrip]

/-- Opening the strip undoes the pressing. -/
theorem openStrip_pressStrip (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    openStrip c (pressStrip c p) = p := by
  ext a
  fin_cases a <;> simp [openStrip, pressStrip, tan_arctan]

/-- Pressing undoes the opening over the strip. -/
theorem pressStrip_openStrip {c : ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p 0 - c ∈ Ioo (-(π / 2)) (π / 2)) : pressStrip c (openStrip c p) = p := by
  ext a
  fin_cases a <;> simp [openStrip, pressStrip, arctan_tan hp.1 hp.2]

/-- The thickened surface is embedded over its picture in the strip. -/
theorem isEmbeddingFamily_pressStrip (c : ℝ) (F : Set ℂ) :
    IsEmbeddingFamily (fun _ : Fin 1 => F) (stripSet c F) fun _ => pressStrip c where
  contDiffOn _ := by
    refine ContDiff.contDiffOn (contDiff_euclidean.2 fun a => ?_)
    have h0 : ∀ b, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p b := fun b =>
      contDiff_euclidean.1 contDiff_id b
    fin_cases a
    · exact contDiff_const.add (contDiff_arctan.comp (h0 0))
    · exact h0 1
    · exact h0 2
  preservesAt _ p _ := by
    refine preservesAt_of_coordinates (g := ![fun s => c + arctan s, id, id])
      (g' := ![1 / (1 + p 0 ^ 2), 1, 1]) (fun q a => ?_) (fun a => ?_) fun a => ?_
    · fin_cases a <;> simp [pressStrip]
    · fin_cases a
      · exact (hasDerivAt_arctan (p 0)).const_add c
      · exact hasDerivAt_id _
      · exact hasDerivAt_id _
    · fin_cases a
      · show (0 : ℝ) < 1 / (1 + p 0 ^ 2)
        positivity
      · exact one_pos
      · exact one_pos
  eq_imp _ _ p _ q _ h := ⟨Subsingleton.elim _ _, by
    rw [← openStrip_pressStrip c p, h, openStrip_pressStrip]⟩
  mapsTo _ p hp := mem_thickening_stripSet.2 ⟨by
    simpa [pressStrip] using ⟨neg_pi_div_two_lt_arctan (p 0), arctan_lt_pi_div_two (p 0)⟩, by
    rwa [openStrip_pressStrip]⟩

/-- The thickened picture in the strip is embedded over the surface. -/
theorem isEmbeddingFamily_openStrip (c : ℝ) (F : Set ℂ) :
    IsEmbeddingFamily (fun _ : Fin 1 => stripSet c F) F fun _ => openStrip c where
  contDiffOn _ p hp := by
    have hc : cos (p 0 - c) ≠ 0 := (cos_pos_of_mem_Ioo (mem_thickening_stripSet.1 hp).1).ne'
    refine ContDiffAt.contDiffWithinAt (contDiffAt_euclidean.2 fun a => ?_)
    have h0 : ∀ b, ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) => p b) p := fun b =>
      contDiffAt_euclidean.1 contDiffAt_id b
    fin_cases a
    · exact (contDiffAt_tan.2 hc).comp p ((h0 0).sub contDiffAt_const)
    · exact h0 1
    · exact h0 2
  preservesAt _ p hp := by
    have hc : 0 < cos (p 0 - c) := cos_pos_of_mem_Ioo (mem_thickening_stripSet.1 hp).1
    refine preservesAt_of_coordinates (g := ![fun s => tan (s - c), id, id])
      (g' := ![1 / cos (p 0 - c) ^ 2, 1, 1]) (fun q a => ?_) (fun a => ?_) fun a => ?_
    · fin_cases a <;> simp [openStrip]
    · fin_cases a
      · exact (hasDerivAt_tan hc.ne').comp_sub_const (p 0) c
      · exact hasDerivAt_id _
      · exact hasDerivAt_id _
    · fin_cases a
      · show (0 : ℝ) < 1 / cos (p 0 - c) ^ 2
        positivity
      · exact one_pos
      · exact one_pos
  eq_imp _ _ p hp q hq h := ⟨Subsingleton.elim _ _, by
    rw [← pressStrip_openStrip (mem_thickening_stripSet.1 hp).1, h,
      pressStrip_openStrip (mem_thickening_stripSet.1 hq).1]⟩
  mapsTo _ _ hp := (mem_thickening_stripSet.1 hp).2

/-- The pictures in strips about lines of distance at least `4` are disjoint. -/
theorem isDisjointFamily_stripSet (F : Fin k → Set ℂ) :
    IsDisjointFamily fun i : Fin k => stripSet (4 * (i : ℕ)) (F i) where
  isOpen _ := isOpen_stripSet _ _
  eq_of_mem {i j w} hi hj := by
    have h1 := hi.1
    have h2 := hj.1
    have h3 := pi_le_four
    by_contra hne
    rcases Nat.lt_or_gt_of_ne fun e : (i : ℕ) = j => hne (Fin.ext e) with h | h
    · have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
      linarith [h1.2, h2.1]
    · have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
      linarith [h1.1, h2.2]

/-- **The map of skeins through the disjoint sum.**  The disjoint sum of the thickened interiors of
the surfaces `F i` is the thickened interior of a surface `G`, with the inclusions `J i` of the
summands.  The classes of framed links in the summands give an isomorphism of the tensor product of
the skeins of the `F i` with the skein of `G`.  Embeddings `E i` with disjoint images over `F'` form
one embedding `e` of the sum, and `ClosedSkein.pushMap` is the map of skeins that `e` induces, read
on the tensor product. -/
theorem ClosedSkein.exists_disjointSum (F : Fin k → Set ℂ) (x v : Rˣ) (z : R) :
    ∃ (G : Set ℂ) (J : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (hJ : IsEmbeddingFamily F G J), (⋃ i, J i '' thickening (F i)) = thickening G ∧
      Function.Bijective (PiTensorProduct.lift (pushMap hJ x v z)) ∧
      ∀ {F' : Set ℂ} {E : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
        (hE : IsEmbeddingFamily F F' E), ∃ (e : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
          (he : IsEmbeddingFamily (fun _ : Fin 1 => G) F' fun _ => e),
          (∀ i, EqOn (e ∘ J i) (E i) (thickening (F i))) ∧
          ∀ P, pushMap hE x v z P = pushMap he x v z fun _ => pushMap hJ x v z P := by
  let c : Fin k → ℝ := fun i => 4 * (i : ℕ)
  have h := isDisjointFamily_stripSet F
  have hJi := fun i => isEmbeddingFamily_pressStrip (c i) (F i)
  have hKi := fun i => isEmbeddingFamily_openStrip (c i) (F i)
  have hJ := h.isEmbeddingFamily.comp_single hJi
  refine ⟨_, _, hJ, ?_, ?_, fun {F' E} hE => ?_⟩
  · ext p
    simp only [mem_iUnion, mem_image]
    constructor
    · rintro ⟨i, q, hq, rfl⟩
      exact hJ.mapsTo i hq
    · intro hp
      obtain ⟨i, hi⟩ := h.mem_thickening_iUnion.1 hp
      exact ⟨i, openStrip (c i) p, (hKi i).mapsTo 0 hi,
        pressStrip_openStrip (mem_thickening_stripSet.1 hi).1⟩
  · let l : ∀ i, ClosedSkein (F i) x v z ≃ₗ[R] ClosedSkein (stripSet (c i) (F i)) x v z := fun i =>
      LinearEquiv.ofLinearMap (pushLinear (hJi i) x v z) (pushLinear (hKi i) x v z)
        (LinearMap.ext fun a => (pushMap_comp (hJi i) (hKi i) x v z fun _ => a).symm.trans
          (DFunLike.congr_fun (pushLinear_of_eqOn_id ((hJi i).comp (hKi i)) (fun p hp =>
            pressStrip_openStrip (mem_thickening_stripSet.1 hp).1) x v z) a))
        (LinearMap.ext fun a => (pushMap_comp (hKi i) (hJi i) x v z fun _ => a).symm.trans
          (DFunLike.congr_fun (pushLinear_of_eqOn_id ((hKi i).comp (hJi i)) (fun p _ =>
            openStrip_pressStrip (c i) p) x v z) a))
    rw [pushMap_eq_compLinearMap h.isEmbeddingFamily hJ hJi fun i _ _ => rfl,
      ← PiTensorProduct.lift_comp_map]
    exact (h.bijective_lift_pushMap x v z).comp (PiTensorProduct.congr l).bijective
  · obtain ⟨e, he, h'⟩ := h.exists_glue (hE.comp_single hKi)
    have hc : ∀ i, EqOn (e ∘ pressStrip (c i)) (E i) (thickening (F i)) := fun i p hp =>
      (h' i ((hJi i).mapsTo 0 hp)).trans (congrArg (E i) (openStrip_pressStrip (c i) p))
    refine ⟨e, he, hc, fun P => ?_⟩
    rw [← pushMap_comp he hJ, pushMap_eq_compLinearMap (hE.comp_single hKi) hE hJi fun i p _ =>
      congrArg (E i) (openStrip_pressStrip (c i) p).symm, pushMap_eq_compLinearMap
      (hE.comp_single hKi) (he.comp hJ) hJi fun i p hp => h' i ((hJi i).mapsTo 0 hp)]

end Homfly
