/-
Orientations of surfaces by charts and of their tangent planes.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.Links2.Proofs.FactorizationHomology.DiscSpace
import Canon.Lemmas.Links3.Proofs.Manifold.Orientable
import Canon.Lemmas.Manifold.HomeomorphPullback
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Manifold.InteriorNearBoundary
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Other.Proofs.Lemmas.Manifold.Surface.OrientationGerms

/-!
# The orientation of a surface

The proofs orient a surface by charts with values in `ℂ`.  Such an orientation agrees with exactly
one official orientation, one of the tangent planes, also if the surface has a boundary.

The proofs pull an orientation back along a homeomorphism.  The official notion pulls back
orientations of the tangent planes along a map with bijective differentials.  If the orientations of
a surface agree, so do their pull-backs.

## Main results

* `Published2.Links.SurfaceOrientation.existsUnique_agree`: the official orientation.
* `Published2.Links.SurfaceOrientation.agree_comap`: for the diffeomorphisms.
* `Published2.Links.SurfaceOrientation.agree_comap_pullback`: for all homeomorphisms.
-/

open Filter Function Set Topology
open scoped Manifold
open Manifold (Orientation)

namespace Published2.Links.SurfaceOrientation

open DiscSpace (Agree coords)

universe u v

section Sign

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]

/-- The inverses of the charts around `x` have the local sign `s` at `x`. -/
def HasSign (o : Canon.SurfaceOrientation S) (oS : Orientation I S) (x : S) (s : ℤ) : Prop :=
  ∀ e ∈ o.charts, x ∈ e.source → oS.HasLocalSign (e.symm ∘ coords.symm) (coords (e x)) s

variable {o : Canon.SurfaceOrientation S} {oS oS' : Orientation I S} {x : S} {s s' : ℤ}

omit [ChartedSpace H S] [IsManifold I 1 S] in
/-- The inverse of a chart as a map of `ℝ²`: it is continuous and injective on an open set. -/
theorem chart_symm (e : OpenPartialHomeomorph S ℂ) : IsOpen (coords.symm ⁻¹' e.target) ∧
    ContinuousOn (e.symm ∘ coords.symm) (coords.symm ⁻¹' e.target) ∧
      InjOn (e.symm ∘ coords.symm) (coords.symm ⁻¹' e.target) ∧
        ∀ x ∈ e.source, coords (e x) ∈ coords.symm ⁻¹' e.target :=
  ⟨e.open_target.preimage coords.symm.continuous,
    e.continuousOn_symm.comp coords.symm.continuous.continuousOn fun _ h => h,
    fun _ ha _ hb h => coords.symm.injective (e.symm.injOn ha hb h), fun x hx => by
      rw [mem_preimage, coords.symm_apply_apply]
      exact e.map_source hx⟩

/-- The sign of one chart is the sign of all. -/
theorem hasSign_of_chart {e : OpenPartialHomeomorph S ℂ} (he : e ∈ o.charts) (hx : x ∈ e.source)
    (h : oS.HasLocalSign (e.symm ∘ coords.symm) (coords (e x)) s) : HasSign o oS x s := by
  intro e' he' hx'
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    coords ∘ (e ∘ e'.symm) ∘ coords.symm
  have hg : g (coords (e' x)) = coords (e x) := by simp [g, e'.left_inv hx']
  have hev : ∀ᶠ y in 𝓝 (coords (e' x)), coords.symm y ∈ (e'.symm.trans e).source := by
    refine ((e'.symm.trans e).open_source.preimage coords.symm.continuous).mem_nhds ?_
    simp [e'.map_source hx', e'.left_inv hx', hx]
  have hop := (LocalDegree.isOrientationPreservingAt_iff_of_continuousAt (g := g)
    (hev.mono fun y hy => coords.continuous.continuousAt.comp
      (((e'.symm.trans e).continuousAt hy).comp coords.symm.continuous.continuousAt))).1
    (o.compatible e' he' e he x ⟨hx', hx⟩)
  refine (Orientation.HasLocalSign.comp_isOrientationPreservingAt (g := g) (hg ▸ h) hop).congr ?_
  filter_upwards [hev] with y hy
  change e.symm (coords.symm (coords (e (e'.symm (coords.symm y))))) = e'.symm (coords.symm y)
  rw [coords.symm_apply_apply]
  exact e.left_inv hy.2

variable (o oS) in
/-- There is a sign at every interior point. -/
theorem exists_hasSign (hx : x ∈ Canon.manifoldInterior 2 S) : ∃ s, HasSign o oS x s := by
  obtain ⟨e, he, hxe⟩ := o.exists_chart x hx
  obtain ⟨h₁, h₂, h₃, h₄⟩ := chart_symm e
  obtain ⟨s, hs⟩ := Orientation.exists_hasLocalSign le_rfl oS h₁ h₂ h₃ (h₄ x hxe)
  exact ⟨s, hasSign_of_chart he hxe hs⟩

/-- There is only one sign at an interior point. -/
theorem HasSign.unique (hx : x ∈ Canon.manifoldInterior 2 S) (h : HasSign o oS x s)
    (h' : HasSign o oS x s') : s = s' := by
  obtain ⟨e, he, hxe⟩ := o.exists_chart x hx
  obtain ⟨h₁, h₂, h₃, h₄⟩ := chart_symm e
  exact (h e he hxe).unique h₁ h₂ h₃ (h₄ x hxe) (h' e he hxe)

/-- The sign is locally constant. -/
theorem HasSign.eventually (hx : x ∈ Canon.manifoldInterior 2 S) (h : HasSign o oS x s) :
    ∀ᶠ y in 𝓝 x, y ∈ Canon.manifoldInterior 2 S ∧ HasSign o oS y s := by
  obtain ⟨e, he, hxe⟩ := o.exists_chart x hx
  obtain ⟨h₁, h₂, h₃, h₄⟩ := chart_symm e
  have hc : Tendsto (fun y => coords (e y)) (𝓝 x) (𝓝 (coords (e x))) :=
    coords.continuous.continuousAt.comp (e.continuousAt hxe)
  filter_upwards [e.open_source.mem_nhds hxe,
    hc.eventually ((h e he hxe).eventually h₁ h₂ h₃ (h₄ x hxe))] with y hy hs
  exact ⟨⟨e.transHomeomorph coords.toHomeomorph, hy⟩, hasSign_of_chart he hy hs⟩

variable (o oS x) in
/-- Near every point, also one of the boundary, the sign is constant. -/
theorem exists_eventually_hasSign : ∃ s, (s = 1 ∨ s = -1) ∧
    ∀ᶠ y in 𝓝 x, y ∈ Canon.manifoldInterior 2 S → HasSign o oS y s := by
  have hint (y : S) : y ∈ Canon.manifoldInterior 2 S ↔ y ∈ (I.boundary S)ᶜ := by
    rw [ModelWithCorners.compl_boundary]
    exact (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph I y).symm
  obtain ⟨W, hW, c, hc, hc', hWc⟩ := Manifold.exists_nhds_isPreconnected_interior (I := I)
    (univ_mem : univ ∈ 𝓝 x)
  rcases c.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · refine ⟨1, Or.inl rfl, ?_⟩
    filter_upwards [hW] with y hy hyi
    exact (hWc ⟨(hint y).1 hyi, hy⟩).elim
  have hci : ∀ y ∈ c, y ∈ Canon.manifoldInterior 2 S := fun y hy => (hint y).2 (hc' hy).2
  obtain ⟨s, hs⟩ := exists_hasSign o oS (hci z hz)
  have hA (s : ℤ) : IsOpen {y | y ∈ Canon.manifoldInterior 2 S ∧ HasSign o oS y s} :=
    isOpen_iff_eventually.2 fun y hy => hy.2.eventually hy.1
  have hB : IsOpen (⋃ s' ≠ s, {y | y ∈ Canon.manifoldInterior 2 S ∧ HasSign o oS y s'}) :=
    isOpen_biUnion fun s' _ => hA s'
  have hsub := hc.subset_left_of_subset_union (hA s) hB ?_ ?_ ⟨z, hz, hci z hz, hs⟩
  · refine ⟨s, ?_, ?_⟩
    · obtain ⟨e, he, hze⟩ := o.exists_chart z (hci z hz)
      exact (hs e he hze).eq_one_or_neg_one
    · filter_upwards [hW] with y hy hyi
      exact (hsub (hWc ⟨(hint y).1 hyi, hy⟩)).2
  · refine disjoint_left.2 fun y hy hy' => ?_
    obtain ⟨s', hs', hy'⟩ := mem_iUnion₂.1 hy'
    exact hs' (hy'.2.unique hy.1 hy.2)
  · intro y hy
    obtain ⟨s', hs'⟩ := exists_hasSign o oS (hci y hy)
    rcases eq_or_ne s' s with rfl | h
    · exact Or.inl ⟨hci y hy, hs'⟩
    · exact Or.inr (mem_iUnion₂.2 ⟨s', h, hci y hy, hs'⟩)

/-- The orientation enters into the sign only at the image of the point. -/
theorem hasLocalSign_of_toFun_eq {f : EuclideanSpace ℝ (Fin 2) → S} {y : EuclideanSpace ℝ (Fin 2)}
    (e : oS'.toFun (f y) = oS.toFun (f y)) (h : oS.HasLocalSign f y s) :
    oS'.HasLocalSign f y s := by
  obtain ⟨A, hA, hop⟩ := h
  exact ⟨A, by rwa [e], hop⟩

/-- Opposite orientations have opposite signs. -/
theorem hasLocalSign_neg_of_toFun_eq_neg {f : EuclideanSpace ℝ (Fin 2) → S}
    {y : EuclideanSpace ℝ (Fin 2)} (e : oS'.toFun (f y) = -oS.toFun (f y))
    (h : oS.HasLocalSign f y s) : oS'.HasLocalSign f y (-s) := by
  obtain ⟨A, ⟨rfl, hA⟩ | ⟨rfl, hA⟩, hop⟩ := h
  · refine ⟨A, Or.inr ⟨rfl, hA.trans ?_⟩, hop⟩
    rw [e]
    exact (neg_neg (oS.toFun (f y))).symm
  · exact ⟨A, Or.inl ⟨neg_neg 1, hA.trans e.symm⟩, hop⟩

/-- An orientation by charts agrees with at most one orientation of the tangent planes. -/
theorem eq_of_agree (h : Agree o oS) (h' : Agree o oS') : oS = oS' := by
  refine Orientation.ext fun x => ?_
  by_contra hne
  have hx := (Orientation.toFun_eq_or_eq_neg oS oS' x).resolve_left hne
  obtain ⟨y, hy, hyi⟩ := (I.dense_interior (M := S)).inter_nhds_nonempty
    (Orientation.eventually_eq_neg_of_eq_neg hx)
  obtain ⟨e, he, hye⟩ := o.exists_chart y
    ((Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph I y).1 hy)
  obtain ⟨h₁, h₂, h₃, h₄⟩ := chart_symm e
  have hf : (e.symm ∘ coords.symm) (coords (e y)) = y := by
    rw [Function.comp_apply, coords.symm_apply_apply, e.left_inv hye]
  have h1 := hasLocalSign_neg_of_toFun_eq_neg (hf.symm ▸ hyi) (h' e he _ (e.map_source hye))
  exact absurd ((h e he _ (e.map_source hye)).unique h₁ h₂ h₃ (h₄ y hye) h1) (by norm_num)

/-- Every orientation by charts agrees with an orientation of the tangent planes. -/
theorem exists_orientation_agree (o : Canon.SurfaceOrientation S) :
    ∃ oS : Orientation I S, Agree o oS := by
  classical
  obtain ⟨oS⟩ : Manifold.IsOrientableB I S := by
    refine Published3.Links.Orientable.isOrientableB_of_degreeOneAtlas
      (A := (fun e => e.transHomeomorph coords.toHomeomorph) '' o.charts) (fun x hx => ?_) ?_
    · obtain ⟨e, he, hxe⟩ := o.exists_chart x
        ((Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph I x).1 hx)
      exact ⟨_, mem_image_of_mem _ he, hxe⟩
    · rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ x hx
      exact o.compatible e he e' he' x hx
  let P (x : S) : Prop := ∀ᶠ y in 𝓝 x, y ∈ Canon.manifoldInterior 2 S → HasSign o oS y 1
  have hP (x : S) : (∀ᶠ y in 𝓝 x, P y) ∧ P x ∨ (∀ᶠ y in 𝓝 x, ¬P y) ∧ ¬P x ∧
      ∀ᶠ y in 𝓝 x, y ∈ Canon.manifoldInterior 2 S → HasSign o oS y (-1) := by
    obtain ⟨s, rfl | rfl, hs⟩ := exists_eventually_hasSign o oS x
    · exact Or.inl ⟨hs.eventually_nhds, hs⟩
    · have key (y : S) (hy : ∀ᶠ z in 𝓝 y, z ∈ Canon.manifoldInterior 2 S → HasSign o oS z (-1)) :
          ¬P y := by
        intro hy'
        obtain ⟨z, hz, hzi⟩ := (I.dense_interior (M := S)).inter_nhds_nonempty (hy.and hy')
        have hz' := (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph I z).1 hz
        exact absurd ((hzi.1 hz').unique hz' (hzi.2 hz')) (by norm_num)
      exact Or.inr ⟨hs.eventually_nhds.mono key, key x hs, hs⟩
  refine ⟨⟨fun x => if P x then oS.toFun x else -oS.toFun x, fun x => ?_⟩, fun e he z hz => ?_⟩
  · rcases hP x with ⟨h, h'⟩ | ⟨h, h', -⟩
    · filter_upwards [h, oS.locally_const x] with y hy hA
      rwa [if_pos hy, if_pos h']
    · filter_upwards [h, (-oS).locally_const x] with y hy hA
      rwa [if_neg hy, if_neg h']
  · have hx : e.symm z ∈ e.source := e.map_target hz
    have hxi : e.symm z ∈ Canon.manifoldInterior 2 S :=
      ⟨e.transHomeomorph coords.toHomeomorph, hx⟩
    have hf : (e.symm ∘ coords.symm) (coords z) = e.symm z := by
      rw [Function.comp_apply, coords.symm_apply_apply]
    rcases hP (e.symm z) with ⟨-, h⟩ | ⟨-, h, h'⟩
    · have h1 := h.self_of_nhds hxi e he hx
      rw [e.right_inv hz] at h1
      exact hasLocalSign_of_toFun_eq (by rw [hf]; exact if_pos h) h1
    · have h1 := h'.self_of_nhds hxi e he hx
      rw [e.right_inv hz] at h1
      exact hasLocalSign_neg_of_toFun_eq_neg (by rw [hf]; exact if_neg h) h1

/-- **Orientations of surfaces.** Every orientation by charts agrees with exactly one orientation
of the tangent planes. -/
theorem existsUnique_agree (o : Canon.SurfaceOrientation S) :
    ∃! oS : Orientation I S, Agree o oS :=
  (exists_orientation_agree o).imp fun _ h => ⟨h, fun _ h' => eq_of_agree h' h⟩

end Sign

variable {H H' : Type} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H'}
  {S : Type u} [TopologicalSpace S] {T : Type v} [TopologicalSpace T] [ChartedSpace H' T]
  [IsManifold I' 1 T] {o : Canon.SurfaceOrientation T} {oT : Orientation I' T}

/-- **The pull-backs agree** along every homeomorphism of class `C¹` with bijective differentials:
if an orientation by charts agrees with one of the tangent planes, then the orientation by charts
that the proofs pull back agrees with the official pull-back. -/
theorem agree_comap [ChartedSpace H S] [IsManifold I 1 S] (h : Agree o oT) (φ : S ≃ₜ T)
    (hφ : ContMDiff I I' 1 φ) (hφ' : ∀ x, Bijective (mfderiv I I' φ x)) :
    Agree (o.comap φ) (oT.comap φ hφ hφ') := by
  rintro _ ⟨c, hc, rfl⟩ z hz
  set e := φ.toOpenPartialHomeomorph.trans c
  have hU : IsOpen (coords.symm ⁻¹' e.target) := e.open_target.preimage coords.symm.continuous
  have hf : ContinuousOn (e.symm ∘ coords.symm) (coords.symm ⁻¹' e.target) :=
    e.continuousOn_symm.comp coords.symm.continuous.continuousOn fun x hx => hx
  have hi : InjOn (e.symm ∘ coords.symm) (coords.symm ⁻¹' e.target) :=
    fun a ha b hb hab => coords.symm.injective (e.symm.injOn ha hb hab)
  have hz' : coords z ∈ coords.symm ⁻¹' e.target := by
    rwa [mem_preimage, coords.symm_apply_apply]
  obtain ⟨s, hs⟩ := Orientation.exists_hasLocalSign le_rfl (oT.comap φ hφ hφ') hU hf hi hz'
  have hint : I.IsInteriorPoint ((e.symm ∘ coords.symm) (coords z)) :=
    (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph I _).2
      ⟨e.transHomeomorph coords.toHomeomorph, e.map_target hz'⟩
  have hs' := hs.comp_homeomorphPreserves (hf.continuousAt (hU.mem_nhds hz')) hint
    (Orientation.homeomorphPreserves_of_forall_preservesAt
      (fun x _ => hφ.mdifferentiable one_ne_zero x)
      fun x _ => Orientation.preserves_comap oT φ hφ hφ' x)
  have hcomp : φ ∘ e.symm ∘ coords.symm = c.symm ∘ coords.symm :=
    funext fun x => φ.apply_symm_apply _
  rw [hcomp] at hs'
  have hzc : z ∈ c.target := hz.1
  obtain rfl := hs'.unique (c.open_target.preimage coords.symm.continuous)
    (c.continuousOn_symm.comp coords.symm.continuous.continuousOn fun x hx => hx)
    (fun a ha b hb hab => coords.symm.injective (c.symm.injOn ha hb hab))
    (by rwa [mem_preimage, coords.symm_apply_apply]) (h c hc z hzc)
  exact hs

/-- **The pull-backs agree** along every homeomorphism, if its source has the charts of its target:
then the homeomorphism is a diffeomorphism. -/
theorem agree_comap_pullback (h : Agree o oT) (φ : S ≃ₜ T) :
    letI := φ.chartedSpacePullback (H := H')
    haveI := φ.isManifold_pullback I' 1
    ∃ (hφ : ContMDiff I' I' 1 φ) (hφ' : ∀ x, Bijective (mfderiv I' I' φ x)),
      Agree (o.comap φ) (oT.comap φ hφ hφ') := by
  let _ := φ.chartedSpacePullback (H := H')
  have := φ.isManifold_pullback I' 1
  have hw : ∀ x, writtenInExtChartAt I' I' x φ = writtenInExtChartAt I' I' (φ x) id := fun x =>
    funext fun z => congrArg (extChartAt I' (φ x)) (φ.apply_symm_apply _)
  have hφ : ContMDiff I' I' 1 φ := fun x => by
    have h1 := contMDiffAt_iff.1 (contMDiffAt_id (I := I') (n := 1) (x := φ x))
    refine contMDiffAt_iff.2 ⟨φ.continuous.continuousAt, ?_⟩
    change ContDiffWithinAt ℝ 1 (writtenInExtChartAt I' I' x φ) _ _
    rw [hw]
    exact h1.2
  have hd : ∀ x, HasMFDerivAt I' I' φ x (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) :=
    fun x => by
      have h1 := hasMFDerivAt_id (I := I') (φ x)
      refine ⟨φ.continuous.continuousAt, ?_⟩
      rw [hw]
      exact h1.2
  refine ⟨hφ, fun x => ?_, agree_comap h φ hφ _⟩
  rw [(hd x).mfderiv]
  exact bijective_id

end Published2.Links.SurfaceOrientation
