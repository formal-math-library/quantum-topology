import Canon.Lemmas.SharedLemmasB.Proofs.DecoratedSurface
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SurfaceTransport
import Canon.Published2.DecoratedSurface.TransportDiffeo

/-!
# Diffeomorphisms of decorated surfaces

The proofs number the marked points of a decorated surface, and their relabellings are the
diffeomorphisms that carry the decorations of one surface to those of another, with a bijection of
the numbers.  They are the official diffeomorphisms of decorated surfaces.

## Main results

* `Published2.Links.DecoratedSurface.relabellingEquiv`: the bijection, which keeps the
  diffeomorphism of surfaces.
-/

open AlgebraicTopology SharedLemmasB.DecoratedSurface BordismB CGP Set
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.DecoratedSurface

variable {r : ℕ}

section MarkedPoint

variable {M N : ClosedOrientedManifold 2}

/-- The position and the vector by which the proofs record an official marked point: the vector is
turned around at a negative point. -/
def tangentOf (p : MarkedPoint r M) : TangentBundle (𝓡 2) M.carrier :=
  ⟨p.pt, if p.positive then p.vec else -p.vec⟩

/-- A marked point is determined by its position and vector, its sign, its colour and its degree. -/
theorem markedPoint_ext {p q : MarkedPoint r M} (h : tangentOf p = tangentOf q)
    (hs : p.positive = q.positive) (hc : p.colour = q.colour) (hd : p.degree = q.degree) :
    p = q := by
  obtain ⟨x, b, v, _, c, d, _⟩ := p
  obtain ⟨y, b', w, _, c', d', _⟩ := q
  obtain rfl : x = y := congrArg Bundle.TotalSpace.proj h
  obtain rfl : b = b' := hs
  refine markedPoint_eq rfl ?_ hc hd
  have h' := Bundle.TotalSpace.mk_injective x h
  cases b
  · exact neg_injective h'
  · exact h'

/-- The position and the vector of the image of a marked point under a diffeomorphism. -/
theorem tangentOf_map (f : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.carrier) (p : MarkedPoint r M) :
    tangentOf (p.map f) = ⟨f p.pt, mfderiv (𝓡 2) (𝓡 2) f p.pt (tangentOf p).2⟩ := by
  refine congrArg (Bundle.TotalSpace.mk _) ?_
  show (if p.positive then _ else _) = mfderiv (𝓡 2) (𝓡 2) f p.pt (if p.positive then _ else _)
  cases p.positive
  · exact (map_neg (mfderiv (𝓡 2) (𝓡 2) f p.pt) p.vec).symm
  · rfl

end MarkedPoint

variable [r.AtLeastTwo] {S T : Canon.DecoratedSurface r}

/-- A numbered point of the proofs is recovered from its official marked point. -/
theorem tangentOf_markOf (i : Fin T.numPoints) : tangentOf (markOf T i) = T.point i := by
  show (⟨(T.point i).proj, if (!T.sign i) = true then
      (if T.sign i then -(T.point i).2 else (T.point i).2) else
      -(if T.sign i then -(T.point i).2 else (T.point i).2)⟩ :
        TangentBundle (𝓡 2) T.surface.carrier) = _
  cases T.sign i <;> simp

/-- A relabelling on the complements of the marked points. -/
def complMap (L : S.Relabelling T) : C(S.Punctured, T.Punctured) :=
  ⟨fun x => ⟨L.toDiffeomorph x, fun h => x.2 (by
    obtain ⟨y, hy, e⟩ := L.image_points.superset h
    exact L.toDiffeomorph.injective e ▸ hy)⟩,
    (L.toDiffeomorph.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- A relabelling keeps the degrees of the marked points. -/
theorem pointDegree_pointEquiv (L : S.Relabelling T) (i : Fin S.numPoints) :
    pointDegree T (L.pointEquiv i) = pointDegree S i := by
  obtain ⟨γ, hγ⟩ := exists_isPointMeridian (S := S.surface)
    (finite_range fun i => (S.point i).proj) (mem_range_self i)
  have hpt : L.toDiffeomorph (S.point i).proj = (T.point (L.pointEquiv i)).proj :=
    (congrArg Bundle.TotalSpace.proj (L.point_eq i)).symm
  have hγ' : Canon.IsPointMeridian T.surface T.points (T.point (L.pointEquiv i)).proj
      ((complMap L).comp γ) := by
    rw [← hpt]
    refine hγ.map_diffeomorph L.toDiffeomorph L.preserves (fun x => ?_) _ fun _ => rfl
    rw [← L.image_points]
    exact L.toDiffeomorph.injective.mem_set_image
  rw [pointDegree_eq _ _ hγ', pointDegree_eq _ _ hγ, L.sign_eq,
    ← L.omega_eq L.punctured L.mapsTo_punctured fun _ => rfl,
    Canon.RelativeCohomologyOne.toHomologyHom_map, Canon.singularHomologyMap_loopHomologyClass]
  congr 3
  exact ContinuousMap.ext fun w => Subtype.ext (L.toDiffeomorph.symm_apply_apply _)

/-- A relabelling carries the official marked points to each other. -/
theorem map_markOf (L : S.Relabelling T) (i : Fin S.numPoints) :
    (markOf S i).map (S' := ClosedOrientedManifold.ofOther T.surface) L.toDiffeomorph =
      markOf T (L.pointEquiv i) := by
  refine markedPoint_ext ?_ (congrArg (!·) (L.sign_eq i).symm)
    (congrArg Bridge.ofOtherObj (L.colour_eq i).symm) (pointDegree_pointEquiv L i).symm
  rw [tangentOf_map, tangentOf_markOf, tangentOf_markOf, L.point_eq]
  rfl

/-- The class of an official decorated surface, in the cohomology of the proofs. -/
theorem equivOther_cohomologyClass (T : Canon.DecoratedSurface r) :
    relativeCohomology.equivOther _ (ofOther T).cohomologyClass = classOf T :=
  AddEquiv.apply_symm_apply _ _

/-- The complement of the numbered points is that of the official marked points. -/
def complTo (T : Canon.DecoratedSurface r) :
    C(T.Punctured, ↥(MarkedPoint.pt '' range (markOf T))ᶜ) :=
  ⟨fun v => ⟨v.1, fun h => v.2 ((pt_image_range_markOf T).le h)⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- The map of complements respects the base points. -/
theorem mapsTo_complTo (T : Canon.DecoratedSurface r) :
    MapsTo (complTo T) T.baseSet (Subtype.val ⁻¹' range T.basePoint) :=
  fun _ h => h

/-- The class of the proofs is recovered from the official one. -/
theorem neg_map_complTo_classOf (T : Canon.DecoratedSurface r) :
    -Canon.RelativeCohomologyOne.map (complTo T) (mapsTo_complTo T) (classOf T) = T.omega :=
  (neg_map_neg_map (complTo T) (mapsTo_complTo T) (complOf T) (mapsTo_complOf T) T.omega).trans
    (Canon.RelativeCohomologyOne.map_id _)

/-- A relabelling respects the base points. -/
theorem mapsTo_complMap (L : S.Relabelling T) : MapsTo (complMap L) S.baseSet T.baseSet :=
  fun _ hx => L.range_basePoint.subset ⟨_, hx, rfl⟩

/-- The class of the first surface is pulled back from that of the second one. -/
theorem map_complMap_omega (L : S.Relabelling T) :
    Canon.RelativeCohomologyOne.map (complMap L) (mapsTo_complMap L) T.omega = S.omega := by
  rw [← L.omega_eq L.punctured L.mapsTo_punctured fun _ => rfl,
    Canon.RelativeCohomologyOne.map_map]
  exact (Canon.RelativeCohomologyOne.map_congr (ContinuousMap.ext fun x => Subtype.ext
    (L.toDiffeomorph.symm_apply_apply _)) _ (mapsTo_id _) _).trans
      (Canon.RelativeCohomologyOne.map_id _)

/-- The official classes of the two surfaces correspond under a relabelling. -/
theorem map_classOf (L : S.Relabelling T) :
    Canon.RelativeCohomologyOne.map ((complTo T).comp ((complMap L).comp (complOf S)))
      (fun x hx => mapsTo_complMap L (x := complOf S x) hx) (classOf T) = classOf S := by
  refine (neg_map_map_eq (f := complOf S) (hf := mapsTo_complOf S) (g := complMap L)
    (hg := mapsTo_complMap L) (hg' := mapsTo_complOf T) rfl T.omega).symm.trans ?_
  rw [map_complMap_omega]
  rfl

/-- If the official class of the first surface is the pull-back of that of the second one along a
diffeomorphism, the class of the second surface is the pull-back of that of the first one along the
inverse diffeomorphism. -/
theorem map_omega_eq (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    {ι : C(↥(MarkedPoint.pt '' range (markOf S))ᶜ, ↥(MarkedPoint.pt '' range (markOf T))ᶜ)}
    {hι : MapsTo ι (Subtype.val ⁻¹' range S.basePoint) (Subtype.val ⁻¹' range T.basePoint)}
    (hv : ∀ x, (ι x : T.surface.carrier) = f x)
    (hc : Canon.RelativeCohomologyOne.map ι hι (classOf T) = classOf S)
    (g : C(T.Punctured, S.Punctured)) (h : MapsTo g T.baseSet S.baseSet)
    (hg : ∀ y, (g y : S.surface.carrier) = f.symm y) :
    Canon.RelativeCohomologyOne.map g h S.omega = T.omega := by
  rw [← neg_map_complTo_classOf S, ← neg_map_complTo_classOf T, map_neg, ← hc,
    Canon.RelativeCohomologyOne.map_map, Canon.RelativeCohomologyOne.map_map]
  refine congrArg Neg.neg ?_
  refine Canon.RelativeCohomologyOne.map_congr (ContinuousMap.ext fun y => Subtype.ext ?_) _ _ _
  exact (hv _).trans ((congrArg f (hg y)).trans (f.apply_symm_apply _))

/-- A diffeomorphism carries the official Lagrangian subspaces to each other if and only if the
Lagrangian subspaces of the proofs correspond. -/
theorem comap_lagrangian_ofOther_iff
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier) :
    (ofOther S).lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) =
        (ofOther T).lagrangian ↔
      T.lagrangian = S.lagrangian.comap (Canon.RealFirstCohomology.map ⟨f, f.continuous⟩) := by
  have h : (ofOther S).lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) =
      (S.lagrangian.comap (Canon.RealFirstCohomology.map ⟨f, f.continuous⟩)).comap
        (otherRealCohomologyEquiv T.surface.carrier).toLinearMap :=
    Submodule.ext fun c => iff_of_eq (congrArg (· ∈ S.lagrangian)
      (otherRealCohomologyEquiv_map ⟨f, f.continuous⟩ c))
  refine (Eq.congr_left h).trans (Iff.trans ?_ eq_comm)
  exact (Submodule.comap_injective_of_surjective
    (otherRealCohomologyEquiv T.surface.carrier).surjective).eq_iff

/-- **A relabelling as an official diffeomorphism of decorated surfaces**, with the same
diffeomorphism of surfaces. -/
def toDiffeo (L : S.Relabelling T) :
    Published2.DecoratedSurface.Diffeo (ofOther S) (ofOther T) where
  toDiffeomorph := L.toDiffeomorph
  carriesDecorations :=
    { preserves := (Manifold.Orientation.preserves_ofOther_iff _ _ _).2 L.preserves
      image_marks := by
        refine (range_comp _ (markOf S)).symm.trans (Eq.trans ?_
          (L.pointEquiv.surjective.range_comp (markOf T)))
        exact congrArg range (funext (map_markOf L))
      isPullbackOn := by
        rw [relativeCohomology.isPullbackOn_iff_equivOther, equivOther_cohomologyClass,
          equivOther_cohomologyClass]
        exact ⟨_, fun x hx => mapsTo_complMap L (x := complOf S x) hx, fun _ => rfl,
          map_classOf L⟩
      comap_lagrangian := (comap_lagrangian_ofOther_iff _).2 L.lagrangian_eq }

/-- A relabelling is determined by its diffeomorphism. -/
theorem injective_toDiffeo : Function.Injective (toDiffeo (S := S) (T := T)) := by
  intro L L' h
  have hf : L.toDiffeomorph = L'.toDiffeomorph := congrArg (·.toDiffeomorph) h
  have hσ : L.pointEquiv = L'.pointEquiv := Equiv.ext fun i => T.injective_point (by
    show (T.point (L.pointEquiv i)).proj = (T.point (L'.pointEquiv i)).proj
    rw [L.point_eq, L'.point_eq, hf])
  cases L
  cases L'
  cases hf
  cases hσ
  rfl

/-- Every official diffeomorphism of decorated surfaces comes from a relabelling. -/
theorem surjective_toDiffeo : Function.Surjective (toDiffeo (S := S) (T := T)) := by
  intro F
  let f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier := F.toDiffeomorph
  have hmarks : MarkedPoint.map F.toDiffeomorph '' range (markOf S) = range (markOf T) :=
    F.carriesDecorations.image_marks
  have hex (i : Fin S.numPoints) : ∃ j, markOf T j = (markOf S i).map F.toDiffeomorph :=
    hmarks.subset ⟨_, mem_range_self i, rfl⟩
  choose σ hσ using hex
  have hpoint (i : Fin S.numPoints) : T.point (σ i) = ⟨f (S.point i).proj,
      Canon.differential (𝓡 2) (𝓡 2) f (S.point i).proj (S.point i).2⟩ := by
    refine (tangentOf_markOf (σ i)).symm.trans ((congrArg tangentOf (hσ i)).trans
      ((tangentOf_map _ _).trans ?_))
    exact congrArg (fun v : TangentBundle (𝓡 2) S.surface.carrier =>
      (⟨f v.proj, Canon.differential (𝓡 2) (𝓡 2) f v.proj v.2⟩ :
        TangentBundle (𝓡 2) T.surface.carrier)) (tangentOf_markOf i)
  have hproj (i : Fin S.numPoints) : (T.point (σ i)).proj = f (S.point i).proj :=
    congrArg Bundle.TotalSpace.proj (hpoint i)
  have hbij : Function.Bijective σ := by
    refine ⟨fun i j h => S.injective_point (f.injective ?_), fun j => ?_⟩
    · exact (hproj i).symm.trans ((congrArg (fun k => (T.point k).proj) h).trans (hproj j))
    · obtain ⟨_, ⟨i, rfl⟩, h⟩ := hmarks.superset (mem_range_self j)
      exact ⟨i, injective_markOf T ((hσ i).trans h)⟩
  obtain ⟨ι, hι, hv, hc⟩ :=
    (relativeCohomology.isPullbackOn_iff_equivOther _ _ _).1 F.carriesDecorations.isPullbackOn
  rw [equivOther_cohomologyClass, equivOther_cohomologyClass] at hc
  have hbase (i : Fin S.numComponents) : ∃ j, T.basePoint j = f (S.basePoint i) := by
    have h := hι (x := ⟨S.basePoint i, (ofOther S).base_notMem i⟩) ⟨i, rfl⟩
    exact (congrArg (· ∈ range T.basePoint) (hv _)).mp h
  refine ⟨⟨f, (Manifold.Orientation.preserves_ofOther_iff _ _ _).1 F.carriesDecorations.preserves,
    Equiv.ofBijective σ hbij, ?_, hpoint, fun i => ?_, fun i => ?_, fun g h hg => ?_,
    (comap_lagrangian_ofOther_iff f).1 F.carriesDecorations.comap_lagrangian⟩, rfl⟩
  · refine subset_antisymm (image_subset_iff.2 ?_) ?_
    · rintro _ ⟨i, rfl⟩
      exact hbase i
    · rintro _ ⟨j, rfl⟩
      obtain ⟨i, hi⟩ := S.bijective_component.2 (ConnectedComponents.mk (f.symm (T.basePoint j)))
      obtain ⟨k, hk⟩ := hbase i
      have h := congrArg f.continuous.connectedComponentsMap hi
      obtain rfl : k = j := T.bijective_component.1 ((congrArg ConnectedComponents.mk hk).trans
        (h.trans (congrArg ConnectedComponents.mk (f.apply_symm_apply _))))
      exact ⟨_, ⟨i, rfl⟩, hk.symm⟩
  · exact Bool.not_inj (congrArg MarkedPoint.positive (hσ i))
  · rw [← Bridge.toOtherObj_ofOtherObj (S.colour i), ← Bridge.toOtherObj_ofOtherObj (T.colour _)]
    exact congrArg (fun m => Bridge.toOtherObj (MarkedPoint.colour m)) (hσ i)
  · exact map_omega_eq f hv hc g h hg

/-- **The relabellings of the proofs are the official diffeomorphisms of decorated surfaces.** For
all decorated surfaces `S` and `T` of the proofs, a relabelling from `S` to `T` corresponds to the
official diffeomorphism of decorated surfaces with the same diffeomorphism of surfaces. -/
def relabellingEquiv (S T : Canon.DecoratedSurface r) :
    S.Relabelling T ≃ Published2.DecoratedSurface.Diffeo (ofOther S) (ofOther T) :=
  Equiv.ofBijective toDiffeo ⟨injective_toDiffeo, surjective_toDiffeo⟩

/-- The correspondence keeps the diffeomorphism of surfaces. -/
theorem toDiffeomorph_relabellingEquiv (L : S.Relabelling T) :
    (relabellingEquiv S T L).toDiffeomorph = L.toDiffeomorph :=
  rfl

end Published2.Links.DecoratedSurface

end
