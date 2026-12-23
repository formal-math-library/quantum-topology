import Canon.Lemmas.Bordism.Higher.BoundaryFamilies
import Canon.Lemmas.CobordismProgram.Bisimplicial.Diagonal
import Canon.Lemmas.HigherCat.CoherentExhaust
import Canon.Lemmas.HigherFusion.Ribbon.Framings.StraightExtension

/-!
# Every constructible bundle has a straightening

A family of constructible bundles of solidly framed manifolds over a simplex has a straightening,
and this can be prescribed over the boundary.  The straightenings of the other bundles of a chain of
isomorphisms are determined by one of the first.  So the map that forgets the straightenings is a
weak equivalence in every degree.

## Main results

* `HigherFusion.ConstructibleBundle.exists_isStraightening_of_faceRetraction`
* `HigherFusion.ConstructibleBundle.StraightChain.exists_eq_straighten`
* `HigherFusion.rlp_monomorphisms_straightToFull`
* `HigherFusion.isWeakEquivalence_straightToFull`
-/

open CategoryTheory Opposite HigherCat HigherBord Set CobordismProgram.Bisimplicial
open scoped Matrix unitInterval

noncomputable section

namespace HigherFusion

open ParameterSpace (cube simplex IsSmooth)
open Region (face lower simplexMap isSmooth_simplexMap simplexMap_comp)

namespace ConstructibleBundle

variable {P Q : ParameterSpace} {l n q : ℕ}

section Bundle

variable {X : ConstructibleBundle P n} {K : ∀ j : Fin (n + 1),
  (P.prod (cube j)).Points (X.unzip j).dim → I → Matrix (Fin 3) (Fin 3) ℝ}

/-- What straightens the bundle that is pulled back along a map of the parameters straightens the
bundle over the parameters that the map fixes. -/
theorem IsStraightening.isStraighteningAt {g : P.Point → P.Point} {hg : IsSmooth g}
    (hK : (X.pull g hg).IsStraightening K) (j : Fin (n + 1)) :
    X.IsStraighteningAt {y | g y = y} K j := by
  have hm : ∀ i, ∀ w ∈ (X.unzip i).space, g w.2.1 = w.2.1 →
      w ∈ ((X.pull g hg).unzip i).space := fun i w hw hy => by
    change (w.1, g w.2.1, w.2.2) ∈ (X.unzip i).space
    rwa [hy]
  refine ⟨(hK.continuousOn j).mono (prod_mono (fun w hw => hm j w hw.1 hw.2) subset_rfl),
    fun w hw hy => hK.apply_one j w (hm j w hw hy), fun w hw hy => hK.det_pos j w (hm j w hw hy),
    fun w hw hy ho => ?_, fun i h w hw hy hi t => ?_⟩
  · have hv : InjOn (fun v => K j w 0 *ᵥ ((X.unzip j).frame (w.1, g w.2.1, w.2.2) *ᵥ v))
        ((X.unzip j).shape.tangent (w.1, g w.2.1, w.2.2)) := hK.injOn j w (hm j w hw hy) ho
    rwa [hy] at hv
  · have ht : K i (X.link i j h (w.1, g w.2.1, w.2.2), w.2.1, lower h w.2.2) t *
        X.frame i j h (w.1, g w.2.1, w.2.2) t = K j w t := hK.link i j h w (hm j w hw hy) hi t
    rwa [hy] at ht

/-- What straightens a bundle over finitely many closed sets straightens it over their union. -/
theorem IsStraighteningAt.iUnion {ι : Type*} [Finite ι] {A : ι → Set P.Point} {j : Fin (n + 1)}
    (hA : ∀ i, IsClosed (A i)) (h : ∀ i, X.IsStraighteningAt (A i) K j) :
    X.IsStraighteningAt (⋃ i, A i) K j := by
  refine ⟨?_, fun w hw hy => ?_, fun w hw hy => ?_, fun w hw hy => ?_, fun i h' w hw hy => ?_⟩
  · have e : {w ∈ (X.unzip j).space | w.2.1 ∈ ⋃ i, A i} ×ˢ (univ : Set I) =
        ⋃ i, {w ∈ (X.unzip j).space | w.2.1 ∈ A i} ×ˢ univ := by
      ext
      simp
    intro z hz
    rw [e, ContinuousWithinAt, nhdsWithin_iUnion, Filter.tendsto_iSup]
    intro i
    by_cases hi : z.1.2.1 ∈ A i
    · exact (h i).continuousOn z ⟨⟨hz.1.1, hi⟩, trivial⟩
    · have hc : IsClosed {z : (P.prod (cube j)).Points (X.unzip j).dim × I | z.1.2.1 ∈ A i} :=
        (hA i).preimage (by fun_prop)
      exact continuousWithinAt_of_notMem_closure fun h =>
        hi (closure_minimal (fun y hy => hy.1.2) hc h)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    exact (h i).apply_one w hw hi
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    exact (h i).det_pos w hw hi
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    exact (h i).injOn w hw hi
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hy
    exact (h k).link i h' w hw hk

end Bundle

/-- **Extension from the boundary.**  Compatible straightenings over the images of a family of
constructible bundles over a simplex under the retractions onto proper faces come from one of the
family. -/
theorem exists_isStraightening_of_faceRetraction {X : ConstructibleBundle (simplex l) n}
    {K : FaceRetraction l → ∀ j : Fin (n + 1), ((simplex l).prod (cube j)).Points (X.unzip j).dim →
      I → Matrix (Fin 3) (Fin 3) ℝ}
    (hK : ∀ α, (X.pull (simplexMap α.1.toOrderHom) (isSmooth_simplexMap _)).IsStraightening (K α))
    (h : ∀ α γ : FaceRetraction l, γ.1 ≫ α.1 = γ.1 →
      (fun j w => K α j (w.1, simplexMap γ.1.toOrderHom w.2.1, w.2.2)) = K γ) :
    ∃ K', X.IsStraightening K' ∧
      ∀ α, (fun j w => K' j (w.1, simplexMap α.1.toOrderHom w.2.1, w.2.2)) = K α := by
  obtain ⟨U, hU⟩ := FaceRetraction.exists_glue
    (u := fun α y (j : Fin (n + 1)) (v : (Fin (X.unzip j).dim → ℝ) × (cube j).Point) =>
      K α j (v.1, y, v.2))
    fun α γ e y => funext fun j => funext fun v => congrFun (congrFun (h α γ e) j) (v.1, y, v.2)
  have hU' : ∀ α j w, simplexMap α.1.toOrderHom w.2.1 = w.2.1 →
      U w.2.1 j (w.1, w.2.2) = K α j w := fun α j w e => congrFun (congrFun (hU α w.2.1 e) j) _
  have hA : ∀ α : FaceRetraction l, IsClosed {y | simplexMap α.1.toOrderHom y = y} := fun α =>
    isClosed_eq (isSmooth_simplexMap _).continuous continuous_id
  obtain ⟨K', hK', hKU⟩ := exists_isStraightening (isClosed_iUnion_of_finite hA) fun j =>
    IsStraighteningAt.iUnion hA fun α => ((hK α).isStraighteningAt j).congr
      (K' := fun j w => U w.2.1 j (w.1, w.2.2)) fun i _ w _ e => hU' α i w e
  refine ⟨K', hK', fun α => funext fun j => funext fun w => ?_⟩
  have hα : simplexMap α.1.toOrderHom (simplexMap α.1.toOrderHom w.2.1) =
      simplexMap α.1.toOrderHom w.2.1 := by
    have e : α.1.toOrderHom.comp α.1.toOrderHom = α.1.toOrderHom :=
      congrArg SimplexCategory.Hom.toOrderHom α.2.1
    exact (congrFun (simplexMap_comp _ _) w.2.1).symm.trans (congrArg (simplexMap · w.2.1) e)
  by_cases hw : w ∈ ((X.pull (simplexMap α.1.toOrderHom) (isSmooth_simplexMap _)).unzip j).space
  · refine (hKU j _ hw (mem_iUnion.2 ⟨α, hα⟩)).trans ((hU' α j _ hα).trans ?_)
    exact congrFun (congrFun (h α α α.2.1) j) w
  · exact (hK'.eq_zero j _ hw).trans ((hK α).eq_zero j w hw).symm

namespace Chain

variable (c : Chain P q n) {a b : Fin (q + 1)} {K : ∀ j : Fin (n + 1),
  (P.prod (cube j)).Points ((c.bundle b).unzip j).dim → I → Matrix (Fin 3) (Fin 3) ℝ}

/-- The matrices over one bundle of a chain that correspond to given ones over another. -/
def transport (a : Fin (q + 1)) (K : ∀ j : Fin (n + 1),
    (P.prod (cube j)).Points ((c.bundle b).unzip j).dim → I → Matrix (Fin 3) (Fin 3) ℝ)
    (j : Fin (n + 1)) :
    (P.prod (cube j)).Points ((c.bundle a).unzip j).dim → I → Matrix (Fin 3) (Fin 3) ℝ :=
  ((c.bundle a).unzip j).space.indicator fun w t =>
    K j (c.iso a b j w, w.2) t * c.isoFrame a b j w t

variable {c}

/-- The corresponding matrices at the points of the unzips. -/
theorem transport_of_mem {j : Fin (n + 1)}
    {w : (P.prod (cube j)).Points ((c.bundle a).unzip j).dim}
    (hw : w ∈ ((c.bundle a).unzip j).space) (t : I) :
    c.transport a K j w t = K j (c.iso a b j w, w.2) t * c.isoFrame a b j w t :=
  congrFun (indicator_of_mem hw _) t

/-- A straightening of one bundle of a chain gives one of every other. -/
theorem isStraightening_transport (hK : (c.bundle b).IsStraightening K) :
    (c.bundle a).IsStraightening (c.transport a K) := by
  have hm : ∀ j, ∀ w ∈ ((c.bundle a).unzip j).space,
      (c.iso a b j w, w.2) ∈ ((c.bundle b).unzip j).space := fun j w hw =>
    (c.isFramedMap a b j).mapsTo w hw (mem_overCube hw)
  refine ⟨fun j w hw => indicator_of_notMem hw _, fun j => ?_, fun j w hw => ?_,
    fun j w hw t ht => ?_, fun j w hw ho => ?_, fun i j h w hw hi t => ?_⟩
  · have hf := c.isFramedMap a b j
    have hs : ((c.bundle a).unzip j).space ⊆
        {w ∈ ((c.bundle a).unzip j).space | w.2 ∈ overCube P j} := fun w hw => ⟨hw, mem_overCube hw⟩
    refine ContinuousOn.congr (ContinuousOn.mul ((hK.continuousOn j).comp
      (f := fun z : (P.prod (cube j)).Points ((c.bundle a).unzip j).dim × I =>
        ((c.iso a b j z.1, z.1.2), z.2)) ?_ fun z hz => ⟨hm j z.1 hz.1, trivial⟩)
          (hf.continuousOn.mono (prod_mono hs subset_rfl))) fun z hz => transport_of_mem hz.1 z.2
    exact (((hf.continuousOn_map.mono hs).comp continuousOn_fst fun z hz => hz.1).prodMk
      (by fun_prop)).prodMk continuousOn_snd
  · rw [transport_of_mem hw, hK.apply_one j _ (hm j w hw),
      (c.isFramedMap a b j).frame_one w hw (mem_overCube hw), one_mul]
  · rw [transport_of_mem hw, Matrix.det_mul]
    exact mul_pos (hK.det_pos j _ (hm j w hw) t ht)
      ((c.isFramedMap a b j).det_pos w hw (mem_overCube hw) t ht)
  · have hwall : ∀ w ∈ ((c.bundle a).unzip j).space,
        (c.iso a b j w, w.2) ∈ ((c.bundle b).unzip j).wall ↔ w ∈ ((c.bundle a).unzip j).wall :=
      fun w hw => ⟨fun h => (congrArg (fun y => (y, w.2) ∈ ((c.bundle a).unzip j).wall)
        ((c.trans a b a j w hw).1.trans (c.refl a j w hw).1)).mp
          ((c.isFramedMap b a j).wall _ h (mem_overCube (hm j w hw))).1,
        fun h => ((c.isFramedMap a b j).wall w h (mem_overCube hw)).1⟩
    obtain ⟨L, hL, hLF⟩ := (c.isFramedMap a b j).hasFDerivWithinAt w hw (mem_overCube hw)
    have hT : ((c.bundle a).unzip j).shape.tangent w ⊆ ((c.bundle a).unzip j).tangent w :=
      tangentConeAt_mono fun y hy => hy.1
    have hLm : MapsTo L (((c.bundle a).unzip j).shape.tangent w)
        (((c.bundle b).unzip j).shape.tangent (c.iso a b j w, w.2)) := fun v hv => by
      refine tangentConeAt_mono ?_ ((hL.mono fun y hy => hy.1).mapsTo_tangent_cone hv)
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨hm j (y, w.2) hy.1, (hwall _ hy.1).trans (hy.2.trans (hwall w hw).symm)⟩
    have hLi : InjOn L (((c.bundle a).unzip j).shape.tangent w) := fun v hv v' hv' e => by
      refine ((c.bundle a).isManifold j).injOn w hw (hT hv) (hT hv') ?_
      have h := (hLF v (hT hv)).symm.trans ((congrArg _ e).trans (hLF v' (hT hv')))
      have h₁ : c.isoFrame b a j (c.iso a b j w, w.2) 0 * c.isoFrame a b j w 0 = 1 :=
        ((c.trans a b a j w hw).2 0).trans ((c.refl a j w hw).2 0)
      simpa [Matrix.mulVec_mulVec, h₁, ← Matrix.mul_assoc] using
        congrArg (c.isoFrame b a j (c.iso a b j w, w.2) 0 *ᵥ ·) h
    refine ((hK.injOn j _ (hm j w hw) ho).comp hLi hLm).congr fun v hv => ?_
    exact (congrArg _ (hLF v (hT hv))).trans (by rw [transport_of_mem hw, Matrix.mulVec_mulVec])
  · have h₁ := c.link a b i j h w hw hi
    have h₂ : (((c.bundle a).link i j h w, w.2.1, lower h w.2.2) :
        (P.prod (cube i)).Points ((c.bundle a).unzip i).dim) ∈ ((c.bundle a).unzip i).space :=
      ((c.bundle a).isFramedMap i j h).mapsTo w hw hi
    rw [transport_of_mem hw, transport_of_mem h₂, mul_assoc, ← h₁.2, ← h₁.1, ← mul_assoc]
    exact congrArg (· * _) (hK.link i j h _ (hm j w hw) hi t)

/-- Over the bundle itself this changes nothing. -/
theorem transport_self (hK : (c.bundle b).IsStraightening K) : c.transport b K = K :=
  funext fun j => funext fun w => by
    by_cases hw : w ∈ ((c.bundle b).unzip j).space
    · funext t
      rw [transport_of_mem hw, (c.refl b j w hw).1, (c.refl b j w hw).2, mul_one]
    · exact (indicator_of_notMem hw _).trans (hK.eq_zero j w hw).symm

variable (c) in
/-- The chain of straightened bundles given by a straightening of the first one. -/
def straighten {K : ∀ j : Fin (n + 1), (P.prod (cube j)).Points ((c.bundle 0).unzip j).dim → I →
    Matrix (Fin 3) (Fin 3) ℝ} (hK : (c.bundle 0).IsStraightening K) : StraightChain P q n where
  toChain := c
  straight a := c.transport a K
  isStraightening a := isStraightening_transport hK
  straight_iso a b j w hw t := by
    have h₁ := c.trans a b 0 j w hw
    have h₂ : (c.iso a b j w, w.2) ∈ ((c.bundle b).unzip j).space :=
      (c.isFramedMap a b j).mapsTo w hw (mem_overCube hw)
    rw [transport_of_mem hw, transport_of_mem h₂, mul_assoc, h₁.2, h₁.1]

/-- The straightening of the first bundle is determined by the chain, also if this is pulled back in
two steps. -/
theorem eq_of_pull_straighten_eq {R : ParameterSpace} (c : Chain R q n) {f : Q.Point → R.Point}
    {g : P.Point → Q.Point} {k : P.Point → R.Point} (e : f ∘ g = k) {hf : IsSmooth f}
    {hg : IsSmooth g} {hk : IsSmooth k} {K : ∀ j : Fin (n + 1), (Q.prod (cube j)).Points
      ((c.bundle 0).unzip j).dim → I → Matrix (Fin 3) (Fin 3) ℝ} {K' : ∀ j : Fin (n + 1),
        (P.prod (cube j)).Points ((c.bundle 0).unzip j).dim → I → Matrix (Fin 3) (Fin 3) ℝ}
    {hK : ((c.pull f hf).bundle 0).IsStraightening K}
    {hK' : ((c.pull k hk).bundle 0).IsStraightening K'}
    (h : ((c.pull f hf).straighten hK).pull g hg = (c.pull k hk).straighten hK') :
    (fun j w => K j (w.1, g w.2.1, w.2.2)) = K' := by
  subst e
  have h' := congrFun (eq_of_heq (StraightChain.mk.inj h).2) 0
  exact (transport_self (c := c.pull (f ∘ g) hk) (hK.pull hg)).symm.trans
    (h'.trans (transport_self hK'))

end Chain

/-- Every chain of straightened bundles is given by a straightening of the first one. -/
theorem StraightChain.exists_eq_straighten (d : StraightChain P q n) {c : Chain P q n}
    (h : d.toChain = c) : ∃ K, ∃ hK : (c.bundle 0).IsStraightening K, d = c.straighten hK := by
  subst h
  refine ⟨_, d.isStraightening 0, StraightChain.ext rfl <| heq_of_eq <| funext fun a =>
    funext fun j => funext fun w => ?_⟩
  by_cases hw : w ∈ ((d.bundle a).unzip j).space
  · exact funext fun t =>
      (d.straight_iso a 0 j w hw t).symm.trans (Chain.transport_of_mem hw t).symm
  · exact ((d.isStraightening a).eq_zero j w hw).trans
      ((Chain.isStraightening_transport (d.isStraightening 0)).eq_zero j w hw).symm

/-- **Extension of chains from the boundary.**  Compatible straightenings of the images of a chain
of isomorphisms under the retractions onto proper faces come from one of the chain. -/
theorem exists_straightChain_of_faceRetraction (c : Chain (simplex l) q n)
    (x : FaceRetraction l → StraightChain (simplex l) q n)
    (hx : ∀ α, (x α).toChain = c.pull (simplexMap α.1.toOrderHom) (isSmooth_simplexMap _))
    (h : ∀ α γ : FaceRetraction l, γ.1 ≫ α.1 = γ.1 →
      (x α).pull (simplexMap γ.1.toOrderHom) (isSmooth_simplexMap _) = x γ) :
    ∃ d : StraightChain (simplex l) q n, d.toChain = c ∧
      ∀ α, d.pull (simplexMap α.1.toOrderHom) (isSmooth_simplexMap _) = x α := by
  choose K hK hxK using fun α => (x α).exists_eq_straighten (hx α)
  have hc (α γ : FaceRetraction l) (e : γ.1 ≫ α.1 = γ.1) :
      (fun j w => K α j (w.1, simplexMap γ.1.toOrderHom w.2.1, w.2.2)) = K γ := by
    have h := h α γ e
    rw [hxK α, hxK γ] at h
    have e' : γ.1.toOrderHom = α.1.toOrderHom.comp γ.1.toOrderHom :=
      congrArg SimplexCategory.Hom.toOrderHom e.symm
    exact Chain.eq_of_pull_straighten_eq c
      ((simplexMap_comp α.1.toOrderHom γ.1.toOrderHom).symm.trans (congrArg simplexMap e'.symm)) h
  obtain ⟨K', hK', hKK⟩ := exists_isStraightening_of_faceRetraction hK hc
  refine ⟨c.straighten hK', rfl, fun α => .trans ?_ (hxK α).symm⟩
  exact StraightChain.ext rfl <| heq_of_eq <| funext fun a =>
    congrArg (Chain.transport (c.pull _ (isSmooth_simplexMap _)) a) (hKK α)

end ConstructibleBundle

open ConstructibleBundle

variable (p : StableProperty)

/-- **Every constructible bundle has a straightening**, also one with given values over a part of
the parameters. -/
theorem rlp_monomorphisms_straightToFull (N A : SimplexCategoryᵒᵖ) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (((straightToFull p).app N).app A) := by
  refine FaceRetraction.rlp_monomorphisms_of_extension fun l y x hx hxx => ?_
  obtain ⟨d, hd, hdx⟩ := exists_straightChain_of_faceRetraction y.1 (fun α => (x α).1)
    (fun α => congrArg Subtype.val (hx α)) fun α γ e => congrArg Subtype.val (hxx α γ e)
  exact ⟨⟨d, fun b => hd ▸ y.2 b⟩, Subtype.ext hd, fun α => Subtype.ext (hdx α)⟩

/-- The straightened constructible bundles are all of them, up to weak equivalence. -/
theorem isWeakEquivalence_straightToFull (N : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence ((Functor.whiskerRight (straightToFull p) diag).app N) :=
  isWeakEquivalence_diag_map _ fun A =>
    isWeakEquivalence_of_rlp_monomorphisms (rlp_monomorphisms_straightToFull p N A)

end HigherFusion

end
