import Canon.HigherFusion.Ribbon.Tube
import Canon.Lemmas.HigherFusion.Ribbon.SmoothPreimage
import Canon.Lemmas.HigherFusion.Ribbon.TangleLines

/-!
# Preimages of families of tangles under tubes

The preimage of a family of curves in the boxes of a cell `K` under a tube `f` from a cell `J` is
again one, in the boxes of `J`.  Here the tube is read over an operator `θ` into the parameters of
`J`, so that the two families have the same parameters.

## Main results

* `HigherFusion.TubeMap.preimage_proper`, `preimage_isClosed`: properness of the preimage.
* `HigherFusion.TubeMap.preimage_submersion`, `preimage_cut_submersive`: its transversality.
* `HigherFusion.TubeMap.mem_tangentSpace_preimage`: its tangent lines.
-/

open scoped ContDiff Matrix Topology

open HigherBord

noncomputable section

namespace HigherFusion.TubeMap

variable {J K : Cell} (f : TubeMap J K) {p : ℕ} (θ : Fin (p + 1) →o Fin (J.dim + 1))

/-- The parameters of a tube read over an operator. -/
def over (x : Total 0 3 p) : SpacePoint J.dim :=
  (x.2.1, ExtSimplex.map θ x.2.2)

/-- The point of the source over `x`, as a point of the space of the image family. -/
def imagePoint (x : Total 0 3 p) : Total 0 3 p :=
  (0, f.ψ (over θ x), x.2.2)

/-- The preimage of a family under a tube read over an operator. -/
def preimage (M : Set (Total 0 3 p)) : Set (Total 0 3 p) :=
  {x | over θ x ∈ f.U ∧ imagePoint f θ x ∈ M}

/-- Reading over an operator is continuous. -/
theorem continuous_over : Continuous (over (J := J) θ) :=
  (continuous_fst.comp continuous_snd).prodMk
    ((ExtSimplex.continuous_map θ).comp (continuous_snd.comp continuous_snd))

/-- The image point depends continuously on the point over the set of the tube. -/
theorem continuousOn_imagePoint : ContinuousOn (imagePoint f θ) {x | over θ x ∈ f.U} :=
  continuousOn_const.prodMk ((continuous_fst.comp_continuousOn
    (f.continuousOn_toTarget.comp (continuous_over θ).continuousOn fun _ h => h)).prodMk
      (continuous_snd.comp continuous_snd).continuousOn)

variable {f θ} {σ : PBordSimplex 0 1 3 K.len p}
  (hσ : σ.I = fun i => (K.I i).spatial (f.param.comp θ))

include hσ in
/-- The image point of a point of the preimage lies in the same interval as in `K`. -/
theorem exists_slab {i : Fin 3} {x : Total 0 3 p}
    (h : K.InSlab i (f.ψ (over θ x), ExtSimplex.map f.param (over θ x).2)) :
    ∃ j, (σ.I i).a j x.2.2 ≤ (imagePoint f θ x).2.1 i ∧
      (imagePoint f θ x).2.1 i ≤ (σ.I i).b j x.2.2 := by
  obtain ⟨j, hj⟩ := h
  refine ⟨j, ?_⟩
  rw [hσ]
  simpa [IntSimplex.spatial, imagePoint, over, OrderHom.comp_coe, ExtSimplex.map_comp] using hj

include hσ in
/-- A family of curves lies in the strand region of the cell. -/
theorem mem_tubeSpace {y : Total 0 3 p} (hy : y ∈ σ.M) :
    ((y.2.1, ExtSimplex.map (f.param.comp θ) y.2.2) : SpacePoint K.dim) ∈ K.tubeSpace := by
  refine ⟨?_, ?_, ?_⟩
  · have h := σ.subset_box y hy
    rw [hσ] at h
    exact h
  · rintro ⟨j, hj⟩
    refine not_mem_slab_of_ne_two σ (show (0 : Fin 3) ≠ 2 by decide) hy j ?_
    rw [hσ]
    exact hj
  · rintro ⟨j, hj⟩
    refine not_mem_slab_of_ne_two σ (show (1 : Fin 3) ≠ 2 by decide) hy j ?_
    rw [hσ]
    exact hj

/-- The preimage lies in the boxes of the source cell. -/
theorem preimage_subset_box (M : Set (Total 0 3 p)) :
    ∀ x ∈ f.preimage θ M, x.2 ∈ boxFamily fun i => (J.I i).spatial θ :=
  fun _ hx => (f.subset hx.1).1

include hσ in
/-- The preimage of a proper family is proper. -/
theorem preimage_proper (L : Set ((Fin 3 → ℝ) × ExtSimplex p))
    (hL : L ⊆ boxFamily fun i => (J.I i).spatial θ) (hLc : IsCompact L) :
    IsCompact (f.preimage θ σ.M ∩ Prod.snd ⁻¹' L) := by
  let φ : (Fin 3 → ℝ) × ExtSimplex p → SpacePoint J.dim := fun q => (q.1, ExtSimplex.map θ q.2)
  have hφ : Continuous φ :=
    continuous_fst.prodMk ((ExtSimplex.continuous_map θ).comp continuous_snd)
  obtain ⟨L', hL', hLc', hbound⟩ := f.bounded (φ '' L)
    (by rintro _ ⟨q, hq, rfl⟩; exact hL hq) (hLc.image hφ)
  let φ' : (Fin 3 → ℝ) × ExtSimplex p → SpacePoint K.dim :=
    fun q => (q.1, ExtSimplex.map (f.param.comp θ) q.2)
  have hφ' : Continuous φ' :=
    continuous_fst.prodMk ((ExtSimplex.continuous_map _).comp continuous_snd)
  let Q : Set ((Fin 3 → ℝ) × ExtSimplex p) := (Prod.fst '' L') ×ˢ (Prod.snd '' L) ∩ φ' ⁻¹' L'
  have hQc : IsCompact Q :=
    ((hLc'.image continuous_fst).prod (hLc.image continuous_snd)).inter_right
      (hLc'.isClosed.preimage hφ')
  have hQ : Q ⊆ boxFamily σ.I := fun q hq => by
    rw [hσ]
    exact hL' hq.2
  have hC : IsCompact (σ.M ∩ Prod.snd ⁻¹' Q) := σ.proper Q hQ hQc
  let W : Set (SpacePoint K.dim) := (fun y => φ' y.2) '' (σ.M ∩ Prod.snd ⁻¹' Q)
  have hW : W ⊆ K.tubeSpace := by
    rintro _ ⟨y, hy, rfl⟩
    exact mem_tubeSpace hσ hy.1
  have hP := f.proper (φ '' L) (by rintro _ ⟨q, hq, rfl⟩; exact hL hq) (hLc.image hφ) W hW
    (hC.image (hφ'.comp continuous_snd))
  set P := {x ∈ f.U | x ∈ φ '' L ∧ (f.ψ x, ExtSimplex.map f.param x.2) ∈ W}
  let B : Set (Total 0 3 p) := Prod.snd ⁻¹' L ∩ over θ ⁻¹' P
  have hB : IsCompact B :=
    ((isCompact_singleton (x := (0 : Fin 0 → ℝ))).prod hLc).of_isClosed_subset
      ((hLc.isClosed.preimage continuous_snd).inter
        (hP.isClosed.preimage (continuous_over θ)))
      fun x hx => ⟨Subsingleton.elim _ _, hx.1⟩
  have heq : f.preimage θ σ.M ∩ Prod.snd ⁻¹' L =
      B ∩ imagePoint f θ ⁻¹' (σ.M ∩ Prod.snd ⁻¹' Q) := by
    ext x
    constructor
    · rintro ⟨⟨hxU, hxM⟩, hxL⟩
      have hxL' := hbound _ hxU ⟨x.2, hxL, rfl⟩
      have hxQ : (imagePoint f θ x).2 ∈ Q :=
        ⟨⟨⟨_, hxL', rfl⟩, ⟨x.2, hxL, rfl⟩⟩, by
          simpa [φ', imagePoint, over, OrderHom.comp_coe, ExtSimplex.map_comp] using hxL'⟩
      refine ⟨⟨hxL, hxU, ⟨x.2, hxL, rfl⟩, imagePoint f θ x, ⟨hxM, hxQ⟩, ?_⟩, hxM, hxQ⟩
      simp [φ', imagePoint, over, OrderHom.comp_coe, ExtSimplex.map_comp]
    · rintro ⟨⟨hxL, hxU, -⟩, hxM, -⟩
      exact ⟨⟨hxU, hxM⟩, hxL⟩
  rw [heq]
  exact ((continuousOn_imagePoint f θ).mono fun x hx => hx.2.1).preimage_isClosed_of_isClosed
    hB.isClosed hC.isClosed |> hB.of_isClosed_subset <| Set.inter_subset_left

include hσ in
/-- The preimage is closed in the boxes. -/
theorem preimage_isClosed (x : Total 0 3 p) (hx : x ∈ closure (f.preimage θ σ.M))
    (hbox : x.2 ∈ boxFamily fun i => (J.I i).spatial θ) : x ∈ f.preimage θ σ.M := by
  have hopen : IsOpen (boxFamily fun i => (J.I i).spatial θ :
      Set ((Fin 3 → ℝ) × ExtSimplex p)) :=
    J.isOpen_box.preimage
      (continuous_fst.prodMk ((ExtSimplex.continuous_map θ).comp continuous_snd))
  have : LocallyCompactSpace (ExtSimplex p) :=
    (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i)
      continuous_const).isClosedEmbedding_subtypeVal.locallyCompactSpace
  obtain ⟨L, hLn, hLb, hLc⟩ := local_compact_nhds (hopen.mem_nhds hbox)
  have h : x ∈ closure (f.preimage θ σ.M ∩ Prod.snd ⁻¹' L) := by
    rw [mem_closure_iff_nhds] at hx ⊢
    intro t ht
    obtain ⟨y, ⟨hyt, hyL⟩, hy⟩ :=
      hx _ (Filter.inter_mem ht (continuous_snd.continuousAt.preimage_mem_nhds hLn))
    exact ⟨y, hyt, hy, hyL⟩
  rw [(preimage_proper hσ L hLb hLc).isClosed.closure_eq] at h
  exact h.1

variable (f θ) in
/-- The extension of the image point map to the ambient vector space. -/
def ambientMap (e : Ambient 0 3 p) : Ambient 0 3 p :=
  (0, f.ψ (e.2.1, ExtSimplex.map θ (retractToSimplex e.2.2)), e.2.2)

variable (f θ) in
/-- The domain of the extended map. -/
def ambientDomain : Set (Ambient 0 3 p) :=
  {e | (e.2.1, ExtSimplex.map θ (retractToSimplex e.2.2)) ∈ f.U}

/-- The domain of the extended map is open. -/
theorem isOpen_ambientDomain : IsOpen (ambientDomain f θ) :=
  f.isOpen.preimage ((continuous_fst.comp continuous_snd).prodMk ((ExtSimplex.continuous_map θ).comp
    (((contDiff_retractToSimplex p).continuous.comp (continuous_snd.comp
      continuous_snd)).subtype_mk _)))

/-- The extended map is smooth on its domain. -/
theorem contDiffOn_ambientMap : ContDiffOn ℝ ∞ (ambientMap f θ) (ambientDomain f θ) := by
  have hη : ContDiff ℝ ∞ fun e : Ambient 0 3 p =>
      (e.2.1, ExtSimplex.pushforward θ (retractToSimplex e.2.2).1) :=
    (contDiff_fst.comp contDiff_snd).prodMk ((ExtSimplex.pushforward θ).contDiff.comp
      ((contDiff_retractToSimplex p).comp (contDiff_snd.comp contDiff_snd)))
  have he : ∀ e : Ambient 0 3 p,
      spaceRetract (e.2.1, ExtSimplex.pushforward θ (retractToSimplex e.2.2).1) =
        (e.2.1, ExtSimplex.map θ (retractToSimplex e.2.2)) := fun e =>
    Prod.ext rfl (retractToSimplex_val (ExtSimplex.map θ (retractToSimplex e.2.2)))
  refine contDiffOn_const.prodMk ((?_ : ContDiffOn ℝ ∞ _ _).prodMk
    (contDiff_snd.comp contDiff_snd).contDiffOn)
  refine (f.smooth.comp hη.contDiffOn fun e h => ?_).congr fun e _ => ?_
  · rw [Set.mem_preimage, he]
    exact h
  · rw [Function.comp_apply, he]

/-- On the space of the family the extended map is the image point map. -/
theorem ambientMap_toAmbient (x : Total 0 3 p) :
    ambientMap f θ x.toAmbient = (imagePoint f θ x).toAmbient :=
  Prod.ext rfl (Prod.ext (by
    simp [ambientMap, imagePoint, over, Total.toAmbient, retractToSimplex_val]) rfl)

/-- A point of the family is in the domain of the extended map when it lies over the tube. -/
theorem mem_ambientDomain {x : Total 0 3 p} (hx : over θ x ∈ f.U) :
    x.toAmbient ∈ ambientDomain f θ := by
  simpa [ambientDomain, Total.toAmbient, retractToSimplex_val, over] using hx

/-- The image of the preimage is the preimage under the extended map. -/
theorem image_preimage (M : Set (Total 0 3 p)) :
    Total.toAmbient '' f.preimage θ M =
      ambientDomain f θ ∩ ambientMap f θ ⁻¹' (Total.toAmbient '' M) := by
  ext e
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨mem_ambientDomain hx.1, _, hx.2, (ambientMap_toAmbient x).symm⟩
  · rintro ⟨hU, y, hy, hye⟩
    have hs : e.2.2 = y.2.2.1 := (congrArg (fun z => z.2.2) hye).symm
    have hr : retractToSimplex e.2.2 = y.2.2 := by rw [hs, retractToSimplex_val]
    refine ⟨(0, e.2.1, y.2.2), ⟨?_, ?_⟩,
      Prod.ext (Subsingleton.elim _ _) (Prod.ext rfl hs.symm)⟩
    · simpa [ambientDomain, hr, over] using hU
    · convert hy using 1
      refine Prod.ext (Subsingleton.elim _ _) (Prod.ext ?_ rfl)
      have h := congrArg (fun z => z.2.1) hye
      simp only [Total.toAmbient, ambientMap, hr] at h
      exact h.symm

/-- The derivative of the extended map at a point of the family keeps the parameter part. -/
theorem fderiv_ambientMap_snd {x : Total 0 3 p} (hx : over θ x ∈ f.U) (e : Ambient 0 3 p) :
    (fderiv ℝ (ambientMap f θ) x.toAmbient e).2.2 = e.2.2 := by
  have hd : DifferentiableAt ℝ (ambientMap f θ) x.toAmbient :=
    (contDiffOn_ambientMap.contDiffAt
      (isOpen_ambientDomain.mem_nhds (mem_ambientDomain hx))).differentiableAt (by simp)
  let P : Ambient 0 3 p →L[ℝ] (Fin (p + 1) → ℝ) :=
    (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) _).comp (ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) _)
  have h : HasFDerivAt (⇑P ∘ ambientMap f θ) (P.comp (fderiv ℝ (ambientMap f θ) x.toAmbient))
      x.toAmbient :=
    P.hasFDerivAt.comp x.toAmbient hd.hasFDerivAt
  rw [show ⇑P ∘ ambientMap f θ = ⇑P from rfl] at h
  exact congrArg (fun L : Ambient 0 3 p →L[ℝ] _ => L e) (h.unique P.hasFDerivAt)

/-- The derivative of the extended map in the directions of space is the derivative of the
slice. -/
theorem fderiv_ambientMap_space {x : Total 0 3 p} (hx : over θ x ∈ f.U) (v : Fin 3 → ℝ) :
    fderiv ℝ (ambientMap f θ) x.toAmbient (0, v, 0) =
      (0, spaceJacobian f.ψ (over θ x) *ᵥ v, 0) := by
  refine Prod.ext (Subsingleton.elim _ _) (Prod.ext ?_ (fderiv_ambientMap_snd hx _))
  have hd : DifferentiableAt ℝ (ambientMap f θ) x.toAmbient :=
    (contDiffOn_ambientMap.contDiffAt
      (isOpen_ambientDomain.mem_nhds (mem_ambientDomain hx))).differentiableAt (by simp)
  have hι : HasFDerivAt (fun y : Fin 3 → ℝ => ((0, y, x.2.2.1) : Ambient 0 3 p))
      ((0 : (Fin 3 → ℝ) →L[ℝ] Fin 0 → ℝ).prod ((ContinuousLinearMap.id ℝ _).prod 0)) x.2.1 :=
    (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _))
  have hx0 : ((0, x.2.1, x.2.2.1) : Ambient 0 3 p) = x.toAmbient :=
    Prod.ext (Subsingleton.elim _ _) rfl
  let Q : Ambient 0 3 p →L[ℝ] (Fin 3 → ℝ) :=
    (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) _).comp (ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) _)
  rw [← hx0] at hd
  have h := Q.hasFDerivAt.comp x.2.1 (hd.hasFDerivAt.comp x.2.1 hι)
  have heq : (⇑Q ∘ ambientMap f θ ∘ fun y : Fin 3 → ℝ => ((0, y, x.2.2.1) : Ambient 0 3 p)) =
      fun y => f.ψ (y, (over θ x).2) := funext fun y => by
    simp [Q, ambientMap, over, retractToSimplex_val]
  rw [heq] at h
  have hu := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] _ => L v)
    (h.unique (f.differentiableAt_slice hx).hasFDerivAt)
  rw [hx0] at hu
  simp only [spaceJacobian, LinearMap.toMatrix'_mulVec, ContinuousLinearMap.coe_coe]
  exact hu

/-- The derivative of the slices of a tube as a restriction of the derivative of its extension. -/
theorem spaceJacobian_eq {x : SpacePoint J.dim} (hx : x ∈ f.U) :
    spaceJacobian f.ψ x = LinearMap.toMatrix' ((fderiv ℝ (fun v => f.ψ (spaceRetract v))
      (x.1, x.2.1)).comp (ContinuousLinearMap.inl ℝ (Fin 3 → ℝ)
        (Fin (J.dim + 1) → ℝ))).toLinearMap := by
  have h := ((f.contDiffAt hx).differentiableAt (by simp)).hasFDerivAt.comp x.1
    (f := fun y : Fin 3 → ℝ => (y, x.2.1)) (hasFDerivAt_prodMk_left (𝕜 := ℝ) x.1 x.2.1)
  have he : ((fun v => f.ψ (spaceRetract v)) ∘ fun y : Fin 3 → ℝ => (y, x.2.1)) =
      fun y => f.ψ (y, x.2) := funext fun y => by simp [spaceRetract, retractToSimplex_val]
  rw [he] at h
  rw [spaceJacobian, h.fderiv]

variable (f) in
/-- The derivative of the slices of a tube is continuous on its set, as a linear map. -/
theorem continuousOn_toLin_spaceJacobian :
    ContinuousOn (fun x => LinearMap.toContinuousLinearMap (Matrix.toLin' (spaceJacobian f.ψ x)))
      f.U := by
  have hd := f.smooth.continuousOn_fderiv_of_isOpen f.isOpen_preimage (by simp)
  have hc : Continuous fun x : SpacePoint J.dim => (x.1, x.2.1) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  refine ((hd.comp hc.continuousOn fun x hx => by
    simpa [spaceRetract, retractToSimplex_val] using hx).clm_comp (continuousOn_const
      (c := ContinuousLinearMap.inl ℝ (Fin 3 → ℝ) (Fin (J.dim + 1) → ℝ)))).congr
    fun x hx => ?_
  rw [spaceJacobian_eq hx, Matrix.toLin'_toMatrix']
  rfl

/-- The splitting of a vector into its spatial part and its parameter part. -/
theorem eq_add (e : Ambient 0 3 p) : e = (0, e.2.1, 0) + (0, 0, e.2.2) :=
  Prod.ext (Subsingleton.elim _ _) (by simp)

/-- The derivative of the extended map, split into space and parameter. -/
theorem fderiv_ambientMap_apply {x : Total 0 3 p} (hx : over θ x ∈ f.U) (v : Fin 3 → ℝ)
    (w : Fin (p + 1) → ℝ) :
    (fderiv ℝ (ambientMap f θ) x.toAmbient (0, v, w)).2.1 =
      spaceJacobian f.ψ (over θ x) *ᵥ v +
        (fderiv ℝ (ambientMap f θ) x.toAmbient (0, 0, w)).2.1 := by
  rw [eq_add (0, v, w), map_add, fderiv_ambientMap_space hx]
  rfl

/-- A matrix onto the horizontal plane and a vector of height one span space. -/
theorem exists_eq_mulVec_add {A : Matrix (Fin 3) (Fin 3) ℝ}
    (h : ∀ w : Fin 3 → ℝ, w 2 = 0 → ∃ v, A *ᵥ v = w) {k : Fin 3 → ℝ} (hk : k 2 = 1)
    (r : Fin 3 → ℝ) : ∃ v, r = A *ᵥ v + r 2 • k := by
  obtain ⟨v, hv⟩ := h (r - r 2 • k) (by simp [hk])
  exact ⟨v, by rw [hv]; abel⟩

/-- A subspace onto the height and the parameters has a vector of height one. -/
theorem exists_vertical_of_cut {S : Submodule ℝ (Ambient 0 3 p)}
    (hS : ∀ w ∈ Submodule.prod (⊤ : Submodule ℝ ({j : Fin 3 // (2 : Fin 3) ≤ j} → ℝ))
      (simplexDirection p), ∃ e ∈ S, cutProj 0 3 p 2 e = w) :
    ∃ k ∈ S, k.2.1 2 = 1 ∧ k.2.2 = 0 :=
  let ⟨k, hk, hkp⟩ := hS ((fun _ => 1), 0) ⟨trivial, zero_mem _⟩
  ⟨k, hk, congrFun (congrArg Prod.fst hkp) ⟨2, le_rfl⟩, congrArg Prod.snd hkp⟩

/-- Where the height rests the derivative is onto the horizontal plane. -/
theorem horizontal_of_singular {x : SpacePoint J.dim} (hx : x ∈ f.U)
    (hdet : (spaceJacobian f.ψ x).det = 0) (w : Fin 3 → ℝ) (hw : w 2 = 0) :
    ∃ v, spaceJacobian f.ψ x *ᵥ v = w := by
  obtain ⟨-, hz⟩ := f.singular x hx hdet
  obtain ⟨v, h0, h1⟩ := f.submersion x hx w
  refine ⟨v, funext fun i => ?_⟩
  fin_cases i
  · exact h0
  · exact h1
  · exact (hz v).trans hw.symm

/-- The derivative of the extended map and a subspace span the ambient space, when over a resting
height the subspace has a vector of height one. -/
theorem exists_fderiv_add {x : Total 0 3 p} (hx : over θ x ∈ f.U)
    {S : Submodule ℝ (Ambient 0 3 p)}
    (hS : (spaceJacobian f.ψ (over θ x)).det = 0 → ∃ k ∈ S, k.2.1 2 = 1 ∧ k.2.2 = 0)
    (y : Ambient 0 3 p) :
    ∃ e, ∃ k ∈ S, y = fderiv ℝ (ambientMap f θ) x.toAmbient e + k := by
  set D := fderiv ℝ (ambientMap f θ) x.toAmbient
  set r := y.2.1 - (D (0, 0, y.2.2)).2.1
  have key : ∀ v (k : Ambient 0 3 p), k ∈ S → k.2.2 = 0 →
      r = spaceJacobian f.ψ (over θ x) *ᵥ v + k.2.1 → ∃ e, ∃ k ∈ S, y = D e + k :=
    fun v k hk hk0 hr => ⟨(0, v, y.2.2), k, hk, Prod.ext (Subsingleton.elim _ _) (Prod.ext (by
      rw [Prod.snd_add, Prod.fst_add, fderiv_ambientMap_apply hx, add_right_comm, ← hr,
        sub_add_cancel]) (by simp [D, fderiv_ambientMap_snd hx, hk0]))⟩
  rcases eq_or_ne (spaceJacobian f.ψ (over θ x)).det 0 with hdet | hdet
  · obtain ⟨k, hk, hk2, hk0⟩ := hS hdet
    obtain ⟨v, hv⟩ := exists_eq_mulVec_add (horizontal_of_singular hx hdet) hk2 r
    exact key v (r 2 • k) (S.smul_mem _ hk) (by simp [hk0]) hv
  · obtain ⟨v, hv⟩ := exists_mulVec_eq hdet r
    exact key v 0 S.zero_mem rfl (by simp [hv])

include hσ in
/-- The preimage is a submanifold submersed onto the parameters. -/
theorem preimage_submersion (x : Total 0 3 p) (hx : x ∈ f.preimage θ σ.M) :
    IsSubmersiveOnAt (1 + p) (Total.toAmbient '' f.preimage θ σ.M) (simplexProj 0 3 p)
      (simplexDirection p) x.toAmbient := by
  rw [image_preimage]
  set A := spaceJacobian f.ψ (over θ x)
  set D := fderiv ℝ (ambientMap f θ) x.toAmbient
  have hD : ∀ v w, D (0, v, w) = (0, A *ᵥ v + (D (0, 0, w)).2.1, w) := fun v w =>
    Prod.ext (Subsingleton.elim _ _) (Prod.ext (fderiv_ambientMap_apply hx.1 v w)
      (fderiv_ambientMap_snd hx.1 _))
  rcases eq_or_ne A.det 0 with hdet | hdet
  · obtain ⟨hs, -⟩ := f.singular _ hx.1 hdet
    obtain ⟨j, hj₁, hj₂⟩ := exists_slab hσ hs
    have h := σ.cut_submersive 2 j _ hx.2 hj₁ hj₂
    rw [← ambientMap_toAmbient] at h
    refine isSubmersiveOnAt_preimage rfl h isOpen_ambientDomain (mem_ambientDomain hx.1)
      contDiffOn_ambientMap (fun S hS => exists_fderiv_add hx.1 fun _ =>
        exists_vertical_of_cut hS) (fun S hS w hw => ?_) fun e he => ?_
    · obtain ⟨k, hk, hkp⟩ := hS ((fun _ => (D (0, 0, w)).2.1 2), w) ⟨trivial, hw⟩
      have hk2 : k.2.1 2 = (D (0, 0, w)).2.1 2 := congrFun (congrArg Prod.fst hkp) ⟨2, le_rfl⟩
      obtain ⟨v, hv⟩ := horizontal_of_singular hx.1 hdet (k.2.1 - (D (0, 0, w)).2.1)
        (by simp [hk2])
      refine ⟨(0, v, w), ?_, rfl⟩
      convert hk using 1
      rw [hD, hv, sub_add_cancel]
      exact Prod.ext (Subsingleton.elim _ _) (Prod.ext rfl (congrArg Prod.snd hkp).symm)
    · have h2 := (Submodule.mem_prod.1 he).2
      rw [show (cutProj 0 3 p 2 (D e)).2 = (D e).2.2 from rfl, fderiv_ambientMap_snd hx.1] at h2
      exact h2
  · have h := σ.submersion _ hx.2
    rw [← ambientMap_toAmbient] at h
    refine isSubmersiveOnAt_preimage rfl h isOpen_ambientDomain (mem_ambientDomain hx.1)
      contDiffOn_ambientMap (fun S _ => exists_fderiv_add hx.1 fun h0 => absurd h0 hdet)
      (fun S hS w hw => ?_) fun e he => ?_
    · obtain ⟨k, hk, hkp⟩ := hS w hw
      obtain ⟨v, hv⟩ := exists_mulVec_eq hdet (k.2.1 - (D (0, 0, w)).2.1)
      refine ⟨(0, v, w), ?_, rfl⟩
      convert hk using 1
      rw [hD, hv, sub_add_cancel]
      exact Prod.ext (Subsingleton.elim _ _) (Prod.ext rfl hkp.symm)
    · rwa [show simplexProj 0 3 p (D e) = (D e).2.2 from rfl, fderiv_ambientMap_snd hx.1] at he

include hσ in
/-- The preimage is cut transversally by the intervals of the source cell. -/
theorem preimage_cut_submersive (i : Fin 3) (j : Fin (J.len i + 1)) (x : Total 0 3 p)
    (hx : x ∈ f.preimage θ σ.M) (h₁ : ((J.I i).spatial θ).a j x.2.2 ≤ x.2.1 i)
    (h₂ : x.2.1 i ≤ ((J.I i).spatial θ).b j x.2.2) :
    IsSubmersiveOnAt (1 + p) (Total.toAmbient '' f.preimage θ σ.M) (cutProj 0 3 p i)
      (Submodule.prod ⊤ (simplexDirection p)) x.toAmbient := by
  have hslab : J.InSlab i (over θ x) := ⟨j, h₁, h₂⟩
  obtain rfl : i = 2 := by
    fin_cases i
    · exact absurd hslab (f.subset hx.1).2.1
    · exact absurd hslab (f.subset hx.1).2.2
    · rfl
  rw [image_preimage]
  obtain ⟨hs, hz, hsur⟩ := f.cut _ hx.1 hslab
  obtain ⟨j', hj₁, hj₂⟩ := exists_slab hσ hs
  have h := σ.cut_submersive 2 j' _ hx.2 hj₁ hj₂
  rw [← ambientMap_toAmbient] at h
  set A := spaceJacobian f.ψ (over θ x)
  set D := fderiv ℝ (ambientMap f θ) x.toAmbient
  have hD : ∀ v w, D (0, v, w) = (0, A *ᵥ v + (D (0, 0, w)).2.1, w) := fun v w =>
    Prod.ext (Subsingleton.elim _ _) (Prod.ext (by
      rw [eq_add (0, v, w), map_add, fderiv_ambientMap_space hx.1]
      rfl) (fderiv_ambientMap_snd hx.1 _))
  refine isSubmersiveOnAt_preimage rfl h isOpen_ambientDomain (mem_ambientDomain hx.1)
    contDiffOn_ambientMap
      (fun S hS => exists_fderiv_add hx.1 fun _ => exists_vertical_of_cut hS)
      (fun S hS w hw => ?_) fun e he => ?_
  · set t : Fin 3 → ℝ := Pi.single 2 (w.1 ⟨2, le_rfl⟩)
    obtain ⟨k, hk, hkp⟩ := hS ((fun _ => (A *ᵥ t + (D (0, 0, w.2)).2.1) 2), w.2) ⟨trivial, hw.2⟩
    have hk2 : k.2.1 2 = (A *ᵥ t + (D (0, 0, w.2)).2.1) 2 :=
      congrFun (congrArg Prod.fst hkp) ⟨2, le_rfl⟩
    obtain ⟨v, hv2, hv⟩ := exists_mulVec_horizontal hz hsur
      (k.2.1 - (A *ᵥ t + (D (0, 0, w.2)).2.1)) (by rw [Pi.sub_apply, hk2, sub_self])
    refine ⟨(0, v + t, w.2), ?_, Prod.ext (funext fun ⟨i, hi⟩ => ?_) rfl⟩
    · convert hk using 1
      rw [hD, Matrix.mulVec_add, hv]
      refine Prod.ext (Subsingleton.elim _ _) (Prod.ext ?_ (congrArg Prod.snd hkp).symm)
      abel_nf
    · obtain rfl : i = 2 := le_antisymm (Fin.le_last i) hi
      simp [cutProj, t, hv2]
  · refine Submodule.mem_prod.2 ⟨trivial, ?_⟩
    have h2 := (Submodule.mem_prod.1 he).2
    rw [show (cutProj 0 3 p 2 (D e)).2 = (D e).2.2 from rfl, fderiv_ambientMap_snd hx.1] at h2
    exact h2

include hσ in
/-- A spatial vector is tangent to the preimage exactly when its image under the derivative of the
tube is tangent to the family. -/
theorem mem_tangentSpace_preimage {x : Total 0 3 p} (hx : x ∈ f.preimage θ σ.M)
    (v : Fin 3 → ℝ) :
    ((0, v, 0) : Ambient 0 3 p) ∈ tangentSpace (Total.toAmbient '' f.preimage θ σ.M) x.toAmbient ↔
      ((0, spaceJacobian f.ψ (over θ x) *ᵥ v, 0) : Ambient 0 3 p) ∈
        tangentSpace (Total.toAmbient '' σ.M) (imagePoint f θ x).toAmbient := by
  obtain ⟨-, c, F, -, hF, -⟩ := σ.submersion _ hx.2
  rw [← ambientMap_toAmbient] at hF ⊢
  rw [image_preimage]
  obtain ⟨G, hG, hd⟩ := exists_isLocalEquation_preimage hF isOpen_ambientDomain
    (mem_ambientDomain hx.1) contDiffOn_ambientMap fun y => by
      obtain ⟨e, rfl⟩ := hF.2.1 y
      obtain ⟨e', k, hk, hek⟩ := exists_fderiv_add hx.1 (S := LinearMap.ker
          (fderiv ℝ F (ambientMap f θ x.toAmbient)).toLinearMap) (fun hdet => by
        obtain ⟨hs, -⟩ := f.singular _ hx.1 hdet
        obtain ⟨j, hj₁, hj₂⟩ := exists_slab hσ hs
        obtain ⟨v, hv2, hv⟩ := exists_vertical_tangent σ hx.2 hj₁ hj₂
        rw [← ambientMap_toAmbient, tangentSpace_eq_ker hF
          ⟨_, hx.2, (ambientMap_toAmbient x).symm⟩] at hv
        exact ⟨_, hv, hv2, rfl⟩) e
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hk
      exact ⟨e', by rw [hek, map_add, hk, add_zero]⟩
  have hmem : x.toAmbient ∈ ambientDomain f θ ∩ ambientMap f θ ⁻¹' (Total.toAmbient '' σ.M) :=
    ⟨mem_ambientDomain hx.1, _, hx.2, (ambientMap_toAmbient x).symm⟩
  rw [mem_tangentSpace_preimage_iff hF ⟨_, hx.2, (ambientMap_toAmbient x).symm⟩ hG hmem hd,
    fderiv_ambientMap_space hx.1]

end HigherFusion.TubeMap
