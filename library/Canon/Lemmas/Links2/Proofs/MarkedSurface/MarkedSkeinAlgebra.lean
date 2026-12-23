import Canon.Bridge.Proofs.Export.Skein.MarkedHom
import Canon.Bridge.Proofs.Skein.Marked.CrossingBack
import Canon.Bridge.Proofs.Skein.Marked.DualMarks
import Canon.Bridge.Proofs.Skein.Marked.TriplesBridge

/-!
# The two skein algebras of a marked surface

One skein algebra of a marked surface is made of links given by bands with ends over a finite set
`B` of boundary points, the other of framed curves in the surface without its marked points. When
each boundary edge of a circle with marked points holds exactly one point of `B`, the two
algebras are the same.

## Main results

* `Published2.Links.MarkedSurface.exists_isDual`: such a set `B` exists for every marked surface
  whose marked points lie on its boundary.
* `Published2.Links.MarkedSurface.exists_markedSkeinAlgEquiv`: the two algebras are isomorphic,
  the class of a link going to the class of its framed curves.
* `Published2.Links.MarkedSurface.mem_span_markedSkeinRelators_iff`: the two sets of skein
  relations have the same consequences.
-/

noncomputable section

open Set Function Canon Canon.Skein Skein Skein.MarkedBridge
open scoped Manifold ContDiff

namespace Published2.Links.MarkedSurface

/-- Finitely many points cut a loop into finitely many pieces. -/
private theorem finite_pieces {X : Type*} [TopologicalSpace X] {g : ℝ → X} (hg : Continuous g)
    {V M : Set X} (hV : g '' Icc 0 1 ⊆ V) (hM : (Icc 0 1 ∩ g ⁻¹' M).Finite) :
    (connectedComponentIn (V \ M) '' (g '' Icc 0 1 \ M)).Finite := by
  set K := Icc 0 1 ∩ g ⁻¹' M
  let T : Set ℝ := Icc 0 1 \ g ⁻¹' M
  let k : ℝ → Set ℝ := fun t => K ∩ Iio t
  -- a piece is determined by the cuts before it
  have hk : ∀ t ∈ T, ∀ t' ∈ T, k t = k t' → t ≤ t' →
      connectedComponentIn (V \ M) (g t) = connectedComponentIn (V \ M) (g t') := by
    refine fun t ht t' ht' h hle => connectedComponentIn_eq
      ((isPreconnected_Icc.image g hg.continuousOn).subset_connectedComponentIn
        ⟨t, left_mem_Icc.2 hle, rfl⟩ ?_ ⟨t', right_mem_Icc.2 hle, rfl⟩)
    rintro _ ⟨s, hs, rfl⟩
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨ht.1.1.trans hs.1, hs.2.trans ht'.1.2⟩
    refine ⟨hV ⟨s, hs', rfl⟩, fun hm => hs.1.not_gt (h.ge ⟨⟨hs', hm⟩, hs.2.lt_of_ne ?_⟩).2⟩
    rintro rfl
    exact ht'.2 hm
  refine ((hM.powerset.subset (image_subset_iff.2 fun t _ => inter_subset_left :
    k '' T ⊆ 𝒫 K)).image fun s => connectedComponentIn (V \ M) (g (invFunOn k T s))).subset ?_
  rintro _ ⟨_, ⟨⟨t, ht, rfl⟩, hm⟩, rfl⟩
  have hT : t ∈ T := ⟨ht, hm⟩
  refine ⟨k t, mem_image_of_mem k hT, ?_⟩
  have h1 := invFunOn_mem (f := k) ⟨t, hT, rfl⟩
  have h2 := invFunOn_eq (f := k) ⟨t, hT, rfl⟩
  rcases le_total (invFunOn k T (k t)) t with h | h
  · exact hk _ h1 _ hT h2 h
  · exact (hk _ hT _ h1 h2.symm h).symm

/-- **End points dual to the marked points exist**: a marked surface whose marked points lie on
its boundary has a finite set of boundary points with one point on each boundary edge of a circle
with marked points. -/
theorem exists_isDual {S : Canon.MarkedSurface} (hS : S.BoundaryMarked) :
    ∃ B : Set S.carrier, IsDual S B := by
  obtain ⟨-, hcirc⟩ := (Canon.MarkedSurface.isTopologicalManifold (S := S)).boundary_circles
  rw [show Canon.manifoldBoundary 2 S.carrier = S.boundary from
    Canon.manifoldBoundary_eq_boundary] at hcirc
  let 𝒟 : Set (Set S.carrier) := ⋃ p ∈ S.marked,
    connectedComponentIn (S.boundary \ S.marked) '' (connectedComponentIn S.boundary p \ S.marked)
  have hfin : 𝒟.Finite := S.marked.finite_toSet.biUnion fun p hp => by
    obtain ⟨-, ⟨ψ⟩⟩ := hcirc ⟨p, hS hp⟩
    let g : ℝ → S.carrier := fun t =>
      (ψ.symm (AddCircle.homeomorphCircle one_ne_zero (t : AddCircle (1 : ℝ)))).1
    have hg : Continuous g := continuous_subtype_val.comp (continuous_subtype_val.comp
      (ψ.symm.continuous.comp ((AddCircle.homeomorphCircle _).continuous.comp
        (AddCircle.continuous_mk' 1))))
    have himg : g '' Icc 0 1 = connectedComponentIn S.boundary p := by
      have h1 := AddCircle.coe_image_Icc_eq (1 : ℝ) 0
      rw [zero_add] at h1
      rw [connectedComponentIn_eq_image (hS hp), ← Subtype.range_coe (s := connectedComponent _),
        ← (ψ.symm.surjective.comp (AddCircle.homeomorphCircle one_ne_zero).surjective).range_comp,
        ← range_comp, ← image_univ, ← h1, ← image_comp]
      rfl
    rw [← himg]
    refine finite_pieces hg (himg.trans_subset (connectedComponentIn_subset _ _)) ?_
    have hinj : InjOn g (Ico 0 1) := fun x hx y hy h =>
      (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 1) (a := 0) (by simpa using hx)
        (by simpa using hy)).1 ((AddCircle.homeomorphCircle one_ne_zero).injective
          (ψ.symm.injective (Subtype.ext (Subtype.ext h))))
    refine (((S.marked.finite_toSet.subset (image_subset_iff.2 inter_subset_right)).of_finite_image
      (hinj.mono inter_subset_left : InjOn g (Ico 0 1 ∩ g ⁻¹' S.marked))).insert 1).subset ?_
    rintro t ⟨ht, hm⟩
    exact ht.2.eq_or_lt.imp id fun h => ⟨⟨ht.1, h⟩, hm⟩
  have := hfin.to_subtype
  choose f hf using fun D : 𝒟 => show ∃ b, b ∈ D.1 by
    obtain ⟨p, hp, x, hx, h⟩ := mem_iUnion₂.1 D.2
    exact ⟨x, h.subset (mem_connectedComponentIn ⟨connectedComponentIn_subset _ _ hx.1, hx.2⟩)⟩
  have h𝒟 : ∀ D : 𝒟, ∃ p ∈ S.marked, p ∈ connectedComponentIn S.boundary (f D) ∧
      f D ∈ S.boundary \ S.marked ∧ connectedComponentIn (S.boundary \ S.marked) (f D) = D := by
    intro D
    obtain ⟨p, hp, x, hx, h⟩ := mem_iUnion₂.1 D.2
    have hfD := hf D
    rw [← h] at hfD ⊢
    refine ⟨p, hp, ?_, connectedComponentIn_subset _ _ hfD, (connectedComponentIn_eq hfD).symm⟩
    rw [← connectedComponentIn_eq (connectedComponentIn_mono x sdiff_subset hfD),
      ← connectedComponentIn_eq hx.1]
    exact mem_connectedComponentIn (hS hp)
  refine ⟨range f, hS, finite_range f, ?_, ?_, ?_⟩
  · rintro _ ⟨D, rfl⟩
    obtain ⟨-, -, -, h, -⟩ := h𝒟 D
    exact h
  · rintro _ ⟨D, rfl⟩
    obtain ⟨p, hp, h, -⟩ := h𝒟 D
    exact ⟨p, hp, h⟩
  · rintro x hx ⟨p, hp, hpx⟩
    have hxp := connectedComponentIn_eq hpx ▸ mem_connectedComponentIn hx.1
    have hD : connectedComponentIn (S.boundary \ S.marked) x ∈ 𝒟 :=
      mem_iUnion₂.2 ⟨p, hp, x, ⟨hxp, hx.2⟩, rfl⟩
    refine ⟨f ⟨_, hD⟩, ⟨mem_range_self _, hf ⟨_, hD⟩⟩, ?_⟩
    rintro _ ⟨⟨D, rfl⟩, hy⟩
    obtain ⟨-, -, -, -, h⟩ := h𝒟 D
    exact congrArg f (Subtype.ext (h.symm.trans (connectedComponentIn_eq hy).symm))

variable {S : Canon.MarkedSurface} {B : Set S.carrier}

/-- **The two skein algebras of a marked surface are isomorphic.** For a finite set `B` of boundary
points, one on each boundary edge of a circle with marked points, the algebra of links with ends
over `B` is that of framed curves of the surface without its marked points. The isomorphism takes
the class of a link to the class of the framed curves along its bands. -/
theorem exists_markedSkeinAlgEquiv (hB : IsDual S B)
    (o : Manifold.Orientation (𝓡∂ 2) S.carrier) (ho : S.orientation = o.toOther)
    (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ φ : Skein.MarkedSkeinModule o B R A ≃ₐ[R] S.MarkedSkeinAlgebra R A,
      ∀ L : Skein.MarkedLink (𝓡∂ 2) B,
        φ (Skein.MarkedSkeinModule.mk o R A L) =
          tangleSkein R A (classEquiv hB) (Skein.MarkedLinkClass.mk L) := by
  obtain ⟨toT, hT⟩ := Export.exists_markedSkeinHom hB o ho R A
  set e := classEquiv hB
  have he : IsAxisCorrespondence hB e := fun _ _ _ _ h hT hL => classEquiv_mk hB h hL hT
  have hrel : ∀ ⦃a b⦄, S.skeinRelation R A a b →
      MonoidAlgebra.lift R (Skein.MarkedSkeinModule o B R A) _ (linkSkein o R A e) a =
        MonoidAlgebra.lift R (Skein.MarkedSkeinModule o B R A) _ (linkSkein o R A e) b := by
    rintro a b (⟨α, αA, αB, h, hA, hB', hK, rfl, rfl⟩ | ⟨β, α, h, h', hK, rfl, rfl⟩)
    · obtain ⟨Lp, L0, Li, hp, h0, hi, hT⟩ :=
        exists_isSkeinTriple_of_kauffmanTriple o ho hB he h hA hB' hK
      rw [map_add, map_smul, map_smul, hp.lift_linkVector R A, h0.lift_linkVector R A,
        hi.lift_linkVector R A, ← sub_eq_zero, ← sub_sub]
      exact (Submodule.Quotient.mk_eq_zero _).2
        (Submodule.subset_span (.inl ⟨Lp, L0, Li, hT, rfl⟩))
    · rw [map_smul, MarkedSurface.linkVector, MarkedSurface.linkVector, MonoidAlgebra.lift_single,
        MonoidAlgebra.lift_single, one_smul, one_smul]
      exact linkSkein_eq_of_isStatedTrivialLoop hB o ho R A e he
        (fun T => (exists_goodParam S.orientation hB.finite T).imp fun _ =>
          Exists.imp fun _ h => ⟨h.1, h.2.1⟩) h h' hK
  let toL : S.MarkedSkeinAlgebra R A →ₐ[R] Skein.MarkedSkeinModule o B R A :=
    RingQuot.liftAlgHom R ⟨MonoidAlgebra.lift R _ _ (linkSkein o R A e), hrel⟩
  have hL : ∀ q, toL (RingQuot.mkAlgHom R (S.skeinRelation R A) (MonoidAlgebra.single q 1)) =
      linkSkein o R A e q := fun q =>
    ((RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (MonoidAlgebra.lift_single _ _ _)).trans
      (one_smul R _)
  refine ⟨AlgEquiv.ofAlgHom toT toL ?_ ?_, hT⟩
  · refine RingQuot.ringQuot_ext' R _ _ (MonoidAlgebra.algHom_ext (fun q => ?_)
      (AlgHom.ext fun r => (AlgHom.commutes _ r).trans (AlgHom.commutes _ r).symm))
    show toT (toL (RingQuot.mkAlgHom R (S.skeinRelation R A) (MonoidAlgebra.single q 1))) = _
    rw [hL]
    obtain ⟨L, hq⟩ := Skein.MarkedLinkClass.mk_surjective (e.symm q)
    rw [show q = e (Skein.MarkedLinkClass.mk L) by rw [hq, MulEquiv.apply_symm_apply],
      linkSkein_apply, hT]
    rfl
  · refine AlgHom.toLinearMap_injective (LinearMap.ext_on
      (Skein.MarkedSkeinModule.span_range_mk o R A) ?_)
    rintro _ ⟨L, rfl⟩
    show toL (toT (Skein.MarkedSkeinModule.mk o R A L)) = Skein.MarkedSkeinModule.mk o R A L
    rw [hT]
    exact (hL _).trans (linkSkein_apply o R A e L)

/-- **The two sets of skein relations have the same consequences.** A combination of classes of
links with ends over `B` is a combination of the skein relations of such links exactly when the
corresponding combination of classes of framed curves vanishes modulo the skein relations of
framed curves. -/
theorem mem_span_markedSkeinRelators_iff (hB : IsDual S B)
    (o : Manifold.Orientation (𝓡∂ 2) S.carrier) (ho : S.orientation = o.toOther)
    (R : Type*) [CommRing R] (A : Rˣ) (x : Skein.MarkedLinkClass (𝓡∂ 2) B →₀ R) :
    x ∈ Submodule.span R (Skein.markedSkeinRelators o B R A) ↔
      RingQuot.mkAlgHom R (S.skeinRelation R A) (Finsupp.linearCombination R
        (fun L => MonoidAlgebra.single (classEquiv hB L) (1 : R)) x) = 0 := by
  obtain ⟨φ, hφ⟩ := exists_markedSkeinAlgEquiv hB o ho R A
  let q : (Skein.MarkedLinkClass (𝓡∂ 2) B →₀ R) →ₗ[R] Skein.MarkedSkeinModule o B R A :=
    Submodule.mkQ _
  have key : φ.toLinearMap ∘ₗ q = (RingQuot.mkAlgHom R (S.skeinRelation R A)).toLinearMap ∘ₗ
      Finsupp.linearCombination R fun L => MonoidAlgebra.single (classEquiv hB L) (1 : R) := by
    refine Finsupp.lhom_ext' fun L => LinearMap.ext_ring ?_
    obtain ⟨L, rfl⟩ := Skein.MarkedLinkClass.mk_surjective L
    refine (hφ L).trans (congrArg (RingQuot.mkAlgHom R (S.skeinRelation R A)) ?_)
    exact ((Finsupp.linearCombination_single R 1 _).trans (one_smul R _)).symm
  exact (Submodule.Quotient.mk_eq_zero _).symm.trans
    ((map_eq_zero_iff φ φ.injective).symm.trans (Eq.congr_left (LinearMap.congr_fun key x)))

end Published2.Links.MarkedSurface

end
