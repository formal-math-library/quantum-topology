import Canon.HigherCat.HoArrow
import Canon.HigherCat.NUple
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.HoPullbackLift

/-!
# Lemmas on the arrows of the homotopy category of a simplicial space

Points of the spaces of arrows and of composition witnesses with constant paths, the arrows of
the homotopy category that they give, and the fact that these are all the arrows when level `0`
has only constant paths, as it has when the levels are discrete. Then functoriality of the
homotopy category under maps of simplicial spaces, and, for bisimplicial spaces, the transport
of a simplex presenting an adjunction along a map, the adjunction presented by identity
arrows and by a degenerate simplex, and the n-uple simplicial space of a bisimplicial space.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

section Point

variable (X : SimplicialObject SSet.{u})

/-- The point of the space of arrows from `x` to `y` given by an arrow `e` with source `x` and
target `y`, with constant paths. -/
noncomputable def mapSpace.point {x y : (X _⦋0⦌) _⦋0⦌} (e : (X _⦋1⦌) _⦋0⦌)
    (hx : edgeSource X e = x) (hy : edgeTarget X e = y) : (mapSpace X x y) _⦋0⦌ :=
  SSet.yonedaEquiv (hoPullback.lift (a := SSet.const e) (b := 𝟙 Δ[0]) (by
    subst hx hy
    ext : 1 <;> simp [SSet.const_comp]))

/-- The point of an arrow with constant paths, taken between its own end points, is the
point `mapSpace.ofEdge`. -/
theorem mapSpace.point_rfl (e : (X _⦋1⦌) _⦋0⦌) :
    mapSpace.point X e rfl rfl = mapSpace.ofEdge X e := rfl

/-- The source of the degenerate arrow on `x` is `x`. -/
theorem mapSpace.edgeSource_σ (x : (X _⦋0⦌) _⦋0⦌) :
    edgeSource X ((X.σ 0).app (op ⦋0⦌) x) = x := by
  have h : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ SimplexCategory.σ 0 = 𝟙 ⦋0⦌ :=
    Subsingleton.elim _ _
  simp [edgeSource, SimplicialObject.σ, ← NatTrans.comp_app_apply, ← Functor.map_comp,
    ← op_comp, h]

/-- The target of the degenerate arrow on `x` is `x`. -/
theorem mapSpace.edgeTarget_σ (x : (X _⦋0⦌) _⦋0⦌) :
    edgeTarget X ((X.σ 0).app (op ⦋0⦌) x) = x := by
  have h : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ SimplexCategory.σ 0 = 𝟙 ⦋0⦌ :=
    Subsingleton.elim _ _
  simp [edgeTarget, SimplicialObject.σ, ← NatTrans.comp_app_apply, ← Functor.map_comp,
    ← op_comp, h]

/-- The identity point of the space of arrows is the point of the degenerate arrow. -/
theorem mapSpace.idPoint_eq_point (x : (X _⦋0⦌) _⦋0⦌) :
    mapSpace.idPoint X x =
      mapSpace.point X ((X.σ 0).app (op ⦋0⦌) x) (mapSpace.edgeSource_σ X x)
        (mapSpace.edgeTarget_σ X x) := rfl

end Point

end HigherCat

namespace HigherCat

section Map

variable {X X' : SimplicialObject SSet.{u}}

/-- A map of simplicial spaces commutes with taking the source of an arrow. -/
theorem edgeSource_map (φ : X ⟶ X') (e : (X _⦋1⦌) _⦋0⦌) :
    edgeSource X' ((φ.app (op ⦋1⦌)).app (op ⦋0⦌) e) =
      (φ.app (op ⦋0⦌)).app (op ⦋0⦌) (edgeSource X e) := by
  have h := congrArg (fun f => f.app (op ⦋0⦌) e)
    (φ.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
  exact h.symm

/-- A map of simplicial spaces commutes with taking the target of an arrow. -/
theorem edgeTarget_map (φ : X ⟶ X') (e : (X _⦋1⦌) _⦋0⦌) :
    edgeTarget X' ((φ.app (op ⦋1⦌)).app (op ⦋0⦌) e) =
      (φ.app (op ⦋0⦌)).app (op ⦋0⦌) (edgeTarget X e) := by
  have h := congrArg (fun f => f.app (op ⦋0⦌) e)
    (φ.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
  exact h.symm

/-- The induced map of spaces of arrows sends the point of an arrow to the point of its
image. -/
theorem mapSpace.map_point (φ : X ⟶ X') {x y : (X _⦋0⦌) _⦋0⦌} (e : (X _⦋1⦌) _⦋0⦌)
    (hx : edgeSource X e = x) (hy : edgeTarget X e = y) :
    (mapSpace.map φ x y).app (op ⦋0⦌) (mapSpace.point X e hx hy) =
      mapSpace.point X' ((φ.app (op ⦋1⦌)).app (op ⦋0⦌) e)
        (by rw [edgeSource_map, hx]) (by rw [edgeTarget_map, hy]) := by
  exact congrArg SSet.yonedaEquiv ((hoPullback.lift_map _ _ _ _ _ _).trans
    (hoPullback.lift_congr _ (SSet.const_comp _ _) (Category.comp_id _)))

end Map

end HigherCat

namespace HigherCat

section Comp

variable (X : SimplicialObject SSet.{u})

/-- The vertex number `i` of a triangle of a simplicial space. -/
abbrev triangleVertex (t : (X _⦋2⦌) _⦋0⦌) (i : Fin 3) : (X _⦋0⦌) _⦋0⦌ :=
  (X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ i).op).app (op ⦋0⦌) t

/-- The source of the face number `j` of a triangle is a vertex of the triangle. -/
theorem edgeSource_δ (t : (X _⦋2⦌) _⦋0⦌) (j : Fin 3) :
    edgeSource X ((X.δ j).app (op ⦋0⦌) t) = triangleVertex X t (j.succAbove 0) := by
  simp only [edgeSource, triangleVertex, SimplicialObject.δ, ← NatTrans.comp_app_apply,
    ← Functor.map_comp, ← op_comp, SimplexCategory.const_comp]
  rfl

/-- The target of the face number `j` of a triangle is a vertex of the triangle. -/
theorem edgeTarget_δ (t : (X _⦋2⦌) _⦋0⦌) (j : Fin 3) :
    edgeTarget X ((X.δ j).app (op ⦋0⦌) t) = triangleVertex X t (j.succAbove 1) := by
  simp only [edgeTarget, triangleVertex, SimplicialObject.δ, ← NatTrans.comp_app_apply,
    ← Functor.map_comp, ← op_comp, SimplexCategory.const_comp]
  rfl

/-- The point of the space of composition witnesses over `(x, y, z)` given by a triangle with
these vertices, with constant paths. -/
noncomputable def compSpace.point {x y z : (X _⦋0⦌) _⦋0⦌} (t : (X _⦋2⦌) _⦋0⦌)
    (hx : triangleVertex X t 0 = x) (hy : triangleVertex X t 1 = y)
    (hz : triangleVertex X t 2 = z) : (compSpace X x y z) _⦋0⦌ :=
  SSet.yonedaEquiv (hoPullback.lift (a := SSet.const t) (b := 𝟙 Δ[0]) (by
    subst hx hy hz
    simp [SSet.const_comp]))

/-- The first arrow of the composition witness of a triangle is the point of its face `d₂`. -/
theorem compSpace.first_point {x y z : (X _⦋0⦌) _⦋0⦌} (t : (X _⦋2⦌) _⦋0⦌)
    (hx : triangleVertex X t 0 = x) (hy : triangleVertex X t 1 = y)
    (hz : triangleVertex X t 2 = z) :
    (compSpace.first X x y z).app (op ⦋0⦌) (compSpace.point X t hx hy hz) =
      mapSpace.point X ((X.δ 2).app (op ⦋0⦌) t) ((edgeSource_δ X t 2).trans hx)
        ((edgeTarget_δ X t 2).trans hy) :=
  congrArg SSet.yonedaEquiv ((hoPullback.lift_map _ _ _ _ _ _).trans
    (hoPullback.lift_congr _ (SSet.const_comp _ _) (Category.comp_id _)))

/-- The second arrow of the composition witness of a triangle is the point of its face
`d₀`. -/
theorem compSpace.second_point {x y z : (X _⦋0⦌) _⦋0⦌} (t : (X _⦋2⦌) _⦋0⦌)
    (hx : triangleVertex X t 0 = x) (hy : triangleVertex X t 1 = y)
    (hz : triangleVertex X t 2 = z) :
    (compSpace.second X x y z).app (op ⦋0⦌) (compSpace.point X t hx hy hz) =
      mapSpace.point X ((X.δ 0).app (op ⦋0⦌) t) ((edgeSource_δ X t 0).trans hy)
        ((edgeTarget_δ X t 0).trans hz) :=
  congrArg SSet.yonedaEquiv ((hoPullback.lift_map _ _ _ _ _ _).trans
    (hoPullback.lift_congr _ (SSet.const_comp _ _) (Category.comp_id _)))

/-- The composite arrow of the composition witness of a triangle is the point of its face
`d₁`. -/
theorem compSpace.composite_point {x y z : (X _⦋0⦌) _⦋0⦌} (t : (X _⦋2⦌) _⦋0⦌)
    (hx : triangleVertex X t 0 = x) (hy : triangleVertex X t 1 = y)
    (hz : triangleVertex X t 2 = z) :
    (compSpace.composite X x y z).app (op ⦋0⦌) (compSpace.point X t hx hy hz) =
      mapSpace.point X ((X.δ 1).app (op ⦋0⦌) t) ((edgeSource_δ X t 1).trans hx)
        ((edgeTarget_δ X t 1).trans hz) :=
  congrArg SSet.yonedaEquiv ((hoPullback.lift_map _ _ _ _ _ _).trans
    (hoPullback.lift_congr _ (SSet.const_comp _ _) (Category.comp_id _)))

end Comp

end HigherCat

namespace HigherCat

section HoArrowLemmas

variable {X X' : SimplicialObject SSet.{u}}

/-- The arrow of the homotopy category given by an arrow `e` of the simplicial space. -/
noncomputable def HoArrow.ofEdge (e : (X _⦋1⦌) _⦋0⦌) : HoArrow X :=
  ⟨edgeSource X e, edgeTarget X e, SSet.π₀.mk (mapSpace.ofEdge X e)⟩

/-- The class of the point of an arrow `e`, between any names of its end points, is the arrow
of the homotopy category given by `e`. -/
theorem HoArrow.mk_point_eq_ofEdge {x y : (X _⦋0⦌) _⦋0⦌} (e : (X _⦋1⦌) _⦋0⦌)
    (hx : edgeSource X e = x) (hy : edgeTarget X e = y) :
    (⟨x, y, SSet.π₀.mk (mapSpace.point X e hx hy)⟩ : HoArrow X) = HoArrow.ofEdge e := by
  subst hx hy
  rfl

/-- The identity arrow of the homotopy category is the arrow given by the degenerate arrow. -/
theorem HoArrow.id_eq_ofEdge (x : (X _⦋0⦌) _⦋0⦌) :
    HoArrow.id x = HoArrow.ofEdge ((X.σ 0).app (op ⦋0⦌) x) :=
  HoArrow.mk_point_eq_ofEdge _ (mapSpace.edgeSource_σ X x) (mapSpace.edgeTarget_σ X x)

/-- Every triangle of a simplicial space exhibits its long edge as a composite of the two
short ones in the homotopy category. -/
theorem HoArrow.isComposite_of_triangle (t : (X _⦋2⦌) _⦋0⦌) :
    HoArrow.IsComposite (HoArrow.ofEdge ((X.δ 2).app (op ⦋0⦌) t))
      (HoArrow.ofEdge ((X.δ 0).app (op ⦋0⦌) t)) (HoArrow.ofEdge ((X.δ 1).app (op ⦋0⦌) t)) :=
  ⟨triangleVertex X t 0, triangleVertex X t 1, triangleVertex X t 2,
    SSet.π₀.mk (mapSpace.point X _ (edgeSource_δ X t 2) (edgeTarget_δ X t 2)),
    SSet.π₀.mk (mapSpace.point X _ (edgeSource_δ X t 0) (edgeTarget_δ X t 0)),
    SSet.π₀.mk (mapSpace.point X _ (edgeSource_δ X t 1) (edgeTarget_δ X t 1)),
    ⟨compSpace.point X t rfl rfl rfl, by rw [compSpace.first_point],
      by rw [compSpace.second_point], by rw [compSpace.composite_point]⟩,
    (HoArrow.mk_point_eq_ofEdge _ _ _).symm, (HoArrow.mk_point_eq_ofEdge _ _ _).symm,
    (HoArrow.mk_point_eq_ofEdge _ _ _).symm⟩

/-- Every face of the doubly degenerate triangle on `x` is the degenerate arrow on `x`. -/
theorem δ_σ_σ (x : (X _⦋0⦌) _⦋0⦌) (j : Fin 3) :
    (X.δ j).app (op ⦋0⦌) ((X.σ 0).app (op ⦋0⦌) ((X.σ 0).app (op ⦋0⦌) x)) =
      (X.σ 0).app (op ⦋0⦌) x := by
  have h : SimplexCategory.δ j ≫ SimplexCategory.σ (0 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1) =
      SimplexCategory.σ (0 : Fin 1) := SimplexCategory.isTerminalZero.hom_ext _ _
  simp only [SimplicialObject.δ, SimplicialObject.σ, ← NatTrans.comp_app_apply,
    ← Functor.map_comp, ← op_comp, h]

/-- The identity arrow is a composite of itself with itself. -/
theorem HoArrow.isComposite_id (x : (X _⦋0⦌) _⦋0⦌) :
    HoArrow.IsComposite (HoArrow.id x) (HoArrow.id x) (HoArrow.id x) := by
  have h := HoArrow.isComposite_of_triangle
    ((X.σ 0).app (op ⦋0⦌) ((X.σ 0).app (op ⦋0⦌) x))
  rw [δ_σ_σ, δ_σ_σ, δ_σ_σ, ← HoArrow.id_eq_ofEdge] at h
  exact h

/-- Identity arrows are invertible. -/
theorem HoArrow.isIso_id (x : (X _⦋0⦌) _⦋0⦌) : (HoArrow.id x : HoArrow X).IsIso :=
  ⟨⟨HoArrow.id x, HoArrow.isComposite_id x⟩, ⟨HoArrow.id x, HoArrow.isComposite_id x⟩⟩

/-- A map of simplicial spaces sends the arrow of an edge to the arrow of its image. -/
theorem HoArrow.map_ofEdge (φ : X ⟶ X') (e : (X _⦋1⦌) _⦋0⦌) :
    HoArrow.map φ (HoArrow.ofEdge e) = HoArrow.ofEdge ((φ.app (op ⦋1⦌)).app (op ⦋0⦌) e) := by
  have h := mapSpace.map_point φ e rfl rfl
  refine Eq.trans ?_ (HoArrow.mk_point_eq_ofEdge _ (by rw [edgeSource_map])
    (by rw [edgeTarget_map]))
  change (⟨_, _, SSet.mapπ₀ (mapSpace.map φ _ _) (SSet.π₀.mk (mapSpace.ofEdge X e))⟩ :
    HoArrow X') = _
  rw [SSet.mapπ₀_mk, ← mapSpace.point_rfl, h]

end HoArrowLemmas

end HigherCat

namespace HigherCat

section ConstantPaths

open Limits

/-- A map from the point to a simplicial set is the constant map at its vertex. -/
theorem eq_const_yonedaEquiv {K : SSet.{u}} (q : Δ[0] ⟶ K) :
    q = SSet.const (SSet.yonedaEquiv q) := by
  rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

/-- Over a base with only constant paths, every point of a homotopy fibre is a point of the
total space with a constant path. -/
theorem hoPullback.exists_eq_lift_of_hasConstantPaths {X Z : SSet.{u}} (hZ : HasConstantPaths Z)
    (f : X ⟶ Z) (z : Δ[0] ⟶ Z) (p : Δ[0] ⟶ hoPullback f z) :
    ∃ (e : X _⦋0⦌) (w : SSet.const e ≫ f = 𝟙 Δ[0] ≫ z),
      p = hoPullback.lift (a := SSet.const e) (b := 𝟙 Δ[0]) w := by
  have h1 : p ≫ hoPullback.fst f z = SSet.const (SSet.yonedaEquiv (p ≫ hoPullback.fst f z)) :=
    eq_const_yonedaEquiv _
  have h2 : p ≫ hoPullback.snd f z = 𝟙 Δ[0] := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have w : SSet.const (SSet.yonedaEquiv (p ≫ hoPullback.fst f z)) ≫ f = 𝟙 Δ[0] ≫ z := by
    rw [← h1, ← h2, Category.assoc, Category.assoc, hZ.hoPullback_condition]
  refine ⟨_, w, ?_⟩
  apply hoPullback.hom_ext
  · rw [hoPullback.lift_fst, ← h1]
  · rw [hoPullback.lift_snd, h2]
  · rw [hoPullback.lift_path, ← Category.assoc, ← h1, Category.assoc, Category.assoc,
      ← Category.assoc (hoPullback.fst f z), hoPullback.condition₀, Category.assoc,
      hZ.ev_comp_const, Category.comp_id]

variable (X : SimplicialObject SSet.{u})

/-- When level `0` has only constant paths, every point of a space of arrows is an arrow with
constant paths. -/
theorem mapSpace.exists_eq_point (h : HasConstantPaths (X _⦋0⦌)) {x y : (X _⦋0⦌) _⦋0⦌}
    (p : (mapSpace X x y) _⦋0⦌) :
    ∃ (e : (X _⦋1⦌) _⦋0⦌) (hx : edgeSource X e = x) (hy : edgeTarget X e = y),
      p = mapSpace.point X e hx hy := by
  obtain ⟨e, w, hp⟩ := hoPullback.exists_eq_lift_of_hasConstantPaths (h.tensor h) _ _
    (SSet.yonedaEquiv.symm p)
  have hx : edgeSource X e = x := by
    have := congrArg (fun q => SSet.yonedaEquiv (q ≫ fst _ _)) w
    simpa [SSet.const_comp, SSet.yonedaEquiv_const] using this
  have hy : edgeTarget X e = y := by
    have := congrArg (fun q => SSet.yonedaEquiv (q ≫ snd _ _)) w
    simpa [SSet.const_comp, SSet.yonedaEquiv_const] using this
  refine ⟨e, hx, hy, ?_⟩
  exact (Equiv.apply_symm_apply SSet.yonedaEquiv p).symm.trans (congrArg SSet.yonedaEquiv hp)

end ConstantPaths

end HigherCat

namespace HigherCat

section ConstantPaths2

variable (X : SimplicialObject SSet.{u})

/-- When level `0` has only constant paths, every point of a space of composition witnesses is
a triangle with constant paths. -/
theorem compSpace.exists_eq_point (h : HasConstantPaths (X _⦋0⦌)) {x y z : (X _⦋0⦌) _⦋0⦌}
    (p : (compSpace X x y z) _⦋0⦌) :
    ∃ (t : (X _⦋2⦌) _⦋0⦌) (hx : triangleVertex X t 0 = x) (hy : triangleVertex X t 1 = y)
      (hz : triangleVertex X t 2 = z), p = compSpace.point X t hx hy hz := by
  obtain ⟨t, w, hp⟩ := hoPullback.exists_eq_lift_of_hasConstantPaths (h.tensor (h.tensor h)) _ _
    (SSet.yonedaEquiv.symm p)
  have hx : triangleVertex X t 0 = x := by
    have := congrArg (fun q => SSet.yonedaEquiv (q ≫ fst _ _)) w
    simpa [SSet.const_comp, SSet.yonedaEquiv_const] using this
  have hy : triangleVertex X t 1 = y := by
    have := congrArg (fun q => SSet.yonedaEquiv (q ≫ snd _ _ ≫ fst _ _)) w
    simpa [SSet.const_comp, SSet.yonedaEquiv_const] using this
  have hz : triangleVertex X t 2 = z := by
    have := congrArg (fun q => SSet.yonedaEquiv (q ≫ snd _ _ ≫ snd _ _)) w
    simpa [SSet.const_comp, SSet.yonedaEquiv_const] using this
  exact ⟨t, hx, hy, hz,
    (Equiv.apply_symm_apply SSet.yonedaEquiv p).symm.trans (congrArg SSet.yonedaEquiv hp)⟩

variable {X}

/-- When level `0` has only constant paths, every arrow of the homotopy category comes from an
arrow of the simplicial space. -/
theorem HoArrow.exists_eq_ofEdge (h : HasConstantPaths (X _⦋0⦌)) (u : HoArrow X) :
    ∃ e : (X _⦋1⦌) _⦋0⦌, u = HoArrow.ofEdge e := by
  obtain ⟨x, y, c⟩ := u
  obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨e, hx, hy, rfl⟩ := mapSpace.exists_eq_point X h p
  exact ⟨e, HoArrow.mk_point_eq_ofEdge e hx hy⟩

/-- The path component of level `1` underlying an arrow of the homotopy category. -/
noncomputable def HoArrow.edgeClass (u : HoArrow X) : SSet.π₀ (X _⦋1⦌) :=
  SSet.mapπ₀ (hoPullback.fst _ _) u.2.2

/-- The path component underlying the arrow given by `e` is the component of `e`. -/
theorem HoArrow.edgeClass_ofEdge (e : (X _⦋1⦌) _⦋0⦌) :
    (HoArrow.ofEdge e).edgeClass = SSet.π₀.mk e :=
  (SSet.mapπ₀_mk (hoPullback.fst _ _) (mapSpace.ofEdge X e)).trans (congrArg SSet.π₀.mk
    ((congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)).trans (SSet.yonedaEquiv_const e)))

/-- When level `0` has only constant paths, composition in the homotopy category is witnessed
by triangles of the simplicial space. -/
theorem HoArrow.isComposite_iff_exists_triangle (h : HasConstantPaths (X _⦋0⦌))
    (u v w : HoArrow X) :
    HoArrow.IsComposite u v w ↔ ∃ t : (X _⦋2⦌) _⦋0⦌,
      u = HoArrow.ofEdge ((X.δ 2).app (op ⦋0⦌) t) ∧ v = HoArrow.ofEdge ((X.δ 0).app (op ⦋0⦌) t) ∧
        w = HoArrow.ofEdge ((X.δ 1).app (op ⦋0⦌) t) := by
  constructor
  · rintro ⟨x, y, z, u', v', w', ⟨p, h1, h2, h3⟩, rfl, rfl, rfl⟩
    obtain ⟨t, hx, hy, hz, rfl⟩ := compSpace.exists_eq_point X h p
    refine ⟨t, ?_, ?_, ?_⟩
    · rw [← h1, compSpace.first_point]
      exact HoArrow.mk_point_eq_ofEdge _ _ _
    · rw [← h2, compSpace.second_point]
      exact HoArrow.mk_point_eq_ofEdge _ _ _
    · rw [← h3, compSpace.composite_point]
      exact HoArrow.mk_point_eq_ofEdge _ _ _
  · rintro ⟨t, rfl, rfl, rfl⟩
    exact HoArrow.isComposite_of_triangle t

end ConstantPaths2

end HigherCat

namespace HigherCat

section Discrete

variable (S : SSet.{u})

/-- For the levelwise discrete simplicial space of a simplicial set, two edges giving the same
arrow of the homotopy category are equal. -/
theorem HoArrow.ofEdge_injective_discrete :
    Function.Injective (HoArrow.ofEdge (X := S ⋙ discrete)) := by
  intro e e' h
  have h' := congrArg HoArrow.edgeClass h
  rw [HoArrow.edgeClass_ofEdge, HoArrow.edgeClass_ofEdge] at h'
  have := congrArg (π₀DiscreteEquiv (S.obj (op ⦋1⦌))) h'
  rwa [π₀DiscreteEquiv_mk, π₀DiscreteEquiv_mk] at this

/-- For the levelwise discrete simplicial space of a simplicial set `S`, the arrows of the
homotopy category are the edges of `S`. -/
noncomputable def HoArrow.discreteEquiv : S.obj (op ⦋1⦌) ≃ HoArrow (S ⋙ discrete) :=
  Equiv.ofBijective (HoArrow.ofEdge (X := S ⋙ discrete))
    ⟨HoArrow.ofEdge_injective_discrete S, fun u =>
      (HoArrow.exists_eq_ofEdge (X := S ⋙ discrete)
        (hasConstantPaths_discrete (S.obj (op ⦋0⦌))) u).imp fun _ h => h.symm⟩

end Discrete

end HigherCat

namespace HigherCat

section General

variable {X X' : SimplicialObject SSet.{u}}

/-- The end points of the three arrows in a composition relation match. -/
theorem HoArrow.IsComposite.endpoints {u v w : HoArrow X} (h : HoArrow.IsComposite u v w) :
    u.tgt = v.src ∧ w.src = u.src ∧ w.tgt = v.tgt := by
  obtain ⟨x, y, z, u', v', w', -, rfl, rfl, rfl⟩ := h
  exact ⟨rfl, rfl, rfl⟩

/-- The source of the identity arrow of `x` is `x`. -/
theorem HoArrow.src_id (x : (X _⦋0⦌) _⦋0⦌) : (HoArrow.id x : HoArrow X).src = x := rfl

/-- The target of the identity arrow of `x` is `x`. -/
theorem HoArrow.tgt_id (x : (X _⦋0⦌) _⦋0⦌) : (HoArrow.id x : HoArrow X).tgt = x := rfl

/-- The source of the image of an arrow is the image of its source. -/
theorem HoArrow.src_map (φ : X ⟶ X') (u : HoArrow X) :
    (u.map φ).src = (φ.app (op ⦋0⦌)).app (op ⦋0⦌) u.src := rfl

/-- The target of the image of an arrow is the image of its target. -/
theorem HoArrow.tgt_map (φ : X ⟶ X') (u : HoArrow X) :
    (u.map φ).tgt = (φ.app (op ⦋0⦌)).app (op ⦋0⦌) u.tgt := rfl

/-- The arrow of the homotopy category given by an arrow `e` of a simplicial space is invertible
exactly when `e` is an invertible arrow of the simplicial space. -/
theorem HoArrow.isIso_ofEdge_iff (e : (X _⦋1⦌) _⦋0⦌) :
    (HoArrow.ofEdge e).IsIso ↔ IsInvertible X e := by
  constructor
  · rintro ⟨⟨v, x, y, z, u', v', w', h, h1, rfl, h3⟩,
      ⟨v₂, x₂, y₂, z₂, u₂, v₂', w₂, h', rfl, h2', h3'⟩⟩
    cases h1
    cases h3
    cases h2'
    cases h3'
    exact ⟨⟨v', h⟩, ⟨u₂, h'⟩⟩
  · rintro ⟨⟨g, h⟩, ⟨g', h'⟩⟩
    exact ⟨⟨⟨_, _, g⟩, _, _, _, _, _, _, h, rfl, rfl, rfl⟩,
      ⟨⟨_, _, g'⟩, _, _, _, _, _, _, h', rfl, rfl, rfl⟩⟩

end General

end HigherCat

namespace HigherCat

section Functoriality

variable {X X' X'' : SimplicialObject SSet.{u}}

/-- The map between spaces of composition witnesses induced by a map `φ` of simplicial spaces:
a triangle of `X` with its three paths goes to its image. -/
noncomputable def compSpace.map (φ : X ⟶ X') (x y z : (X _⦋0⦌) _⦋0⦌) :
    compSpace X x y z ⟶ compSpace X' ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) x)
      ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) y) ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) z) :=
  hoPullback.map (φ.app (op ⦋2⦌)) (𝟙 Δ[0])
    (φ.app (op ⦋0⦌) ⊗ₘ (φ.app (op ⦋0⦌) ⊗ₘ φ.app (op ⦋0⦌)))
    (by
      ext : 1
      · simp
      · ext : 1 <;> simp)
    (by
      ext : 1
      · simp [SSet.const_comp]
      · ext : 1 <;> simp [SSet.const_comp])

/-- The induced map of composition witnesses is compatible with taking the first arrow. -/
theorem compSpace.map_first (φ : X ⟶ X') (x y z : (X _⦋0⦌) _⦋0⦌) :
    compSpace.map φ x y z ≫ compSpace.first X' _ _ _ =
      compSpace.first X x y z ≫ mapSpace.map φ x y := by
  have hδ : φ.app (op ⦋2⦌) ≫ X'.δ 2 = X.δ 2 ≫ φ.app (op ⦋1⦌) :=
    (φ.naturality (SimplexCategory.δ 2).op).symm
  have hc : (φ.app (op ⦋0⦌) ⊗ₘ (φ.app (op ⦋0⦌) ⊗ₘ φ.app (op ⦋0⦌))) ≫
      lift (fst _ _) (snd _ _ ≫ fst _ _) =
      lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ (φ.app (op ⦋0⦌) ⊗ₘ φ.app (op ⦋0⦌)) := by
    ext : 1 <;> simp
  unfold compSpace.map compSpace.first mapSpace.map compSpace mapSpace
  apply hoPullback.hom_ext
  · simp only [Category.assoc, hoPullback.map_fst, hoPullback.map_fst_assoc, hδ]
  · simp only [Category.assoc, hoPullback.map_snd, hoPullback.map_snd_assoc]
  · simp only [Category.assoc, hoPullback.map_path, hoPullback.map_path_assoc,
      ← Functor.map_comp, hc]

/-- The induced map of composition witnesses is compatible with taking the second arrow. -/
theorem compSpace.map_second (φ : X ⟶ X') (x y z : (X _⦋0⦌) _⦋0⦌) :
    compSpace.map φ x y z ≫ compSpace.second X' _ _ _ =
      compSpace.second X x y z ≫ mapSpace.map φ y z := by
  have hδ : φ.app (op ⦋2⦌) ≫ X'.δ 0 = X.δ 0 ≫ φ.app (op ⦋1⦌) :=
    (φ.naturality (SimplexCategory.δ 0).op).symm
  have hc : (φ.app (op ⦋0⦌) ⊗ₘ (φ.app (op ⦋0⦌) ⊗ₘ φ.app (op ⦋0⦌))) ≫ snd _ _ =
      snd _ _ ≫ (φ.app (op ⦋0⦌) ⊗ₘ φ.app (op ⦋0⦌)) := by
    simp
  unfold compSpace.map compSpace.second mapSpace.map compSpace mapSpace
  apply hoPullback.hom_ext
  · simp only [Category.assoc, hoPullback.map_fst, hoPullback.map_fst_assoc, hδ]
  · simp only [Category.assoc, hoPullback.map_snd, hoPullback.map_snd_assoc]
  · simp only [Category.assoc, hoPullback.map_path, hoPullback.map_path_assoc,
      ← Functor.map_comp, hc]

/-- The induced map of composition witnesses is compatible with taking the composite arrow. -/
theorem compSpace.map_composite (φ : X ⟶ X') (x y z : (X _⦋0⦌) _⦋0⦌) :
    compSpace.map φ x y z ≫ compSpace.composite X' _ _ _ =
      compSpace.composite X x y z ≫ mapSpace.map φ x z := by
  have hδ : φ.app (op ⦋2⦌) ≫ X'.δ 1 = X.δ 1 ≫ φ.app (op ⦋1⦌) :=
    (φ.naturality (SimplexCategory.δ 1).op).symm
  have hc : (φ.app (op ⦋0⦌) ⊗ₘ (φ.app (op ⦋0⦌) ⊗ₘ φ.app (op ⦋0⦌))) ≫
      lift (fst _ _) (snd _ _ ≫ snd _ _) =
      lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ (φ.app (op ⦋0⦌) ⊗ₘ φ.app (op ⦋0⦌)) := by
    ext : 1 <;> simp
  unfold compSpace.map compSpace.composite mapSpace.map compSpace mapSpace
  apply hoPullback.hom_ext
  · simp only [Category.assoc, hoPullback.map_fst, hoPullback.map_fst_assoc, hδ]
  · simp only [Category.assoc, hoPullback.map_snd, hoPullback.map_snd_assoc]
  · simp only [Category.assoc, hoPullback.map_path, hoPullback.map_path_assoc,
      ← Functor.map_comp, hc]

/-- A map of simplicial spaces preserves composition of classes of arrows. -/
theorem IsComposite.map (φ : X ⟶ X') {x y z : (X _⦋0⦌) _⦋0⦌} {u : SSet.π₀ (mapSpace X x y)}
    {v : SSet.π₀ (mapSpace X y z)} {w : SSet.π₀ (mapSpace X x z)} (h : IsComposite X u v w) :
    IsComposite X' (SSet.mapπ₀ (mapSpace.map φ x y) u) (SSet.mapπ₀ (mapSpace.map φ y z) v)
      (SSet.mapπ₀ (mapSpace.map φ x z) w) := by
  obtain ⟨t, rfl, rfl, rfl⟩ := h
  refine ⟨(compSpace.map φ x y z).app (op ⦋0⦌) t, ?_, ?_, ?_⟩
  · rw [SSet.mapπ₀_mk]
    exact congrArg SSet.π₀.mk
      (congrArg (fun f => f.app (op ⦋0⦌) t) (compSpace.map_first φ x y z))
  · rw [SSet.mapπ₀_mk]
    exact congrArg SSet.π₀.mk
      (congrArg (fun f => f.app (op ⦋0⦌) t) (compSpace.map_second φ x y z))
  · rw [SSet.mapπ₀_mk]
    exact congrArg SSet.π₀.mk
      (congrArg (fun f => f.app (op ⦋0⦌) t) (compSpace.map_composite φ x y z))

/-- A map of simplicial spaces preserves composition in the homotopy categories. -/
theorem HoArrow.IsComposite.map (φ : X ⟶ X') {u v w : HoArrow X}
    (h : HoArrow.IsComposite u v w) :
    HoArrow.IsComposite (u.map φ) (v.map φ) (w.map φ) := by
  obtain ⟨x, y, z, u', v', w', h, rfl, rfl, rfl⟩ := h
  exact ⟨_, _, _, _, _, _, HigherCat.IsComposite.map φ h, rfl, rfl, rfl⟩

/-- A map of simplicial spaces sends identity arrows to identity arrows. -/
theorem HoArrow.map_id_arrow (φ : X ⟶ X') (x : (X _⦋0⦌) _⦋0⦌) :
    (HoArrow.id x).map φ = HoArrow.id ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) x) := by
  rw [HoArrow.id_eq_ofEdge, HoArrow.map_ofEdge, HoArrow.id_eq_ofEdge]
  have h : (φ.app (op ⦋1⦌)).app (op ⦋0⦌) ((X.σ 0).app (op ⦋0⦌) x) =
      (X'.σ 0).app (op ⦋0⦌) ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) x) :=
    congrArg (fun f => f.app (op ⦋0⦌) x) (φ.naturality (SimplexCategory.σ 0).op)
  exact congrArg HoArrow.ofEdge h

/-- A map of simplicial spaces sends invertible arrows of the homotopy category to invertible
arrows. -/
theorem HoArrow.IsIso.map (φ : X ⟶ X') {u : HoArrow X} (h : u.IsIso) : (u.map φ).IsIso := by
  obtain ⟨⟨v, hv⟩, ⟨v', hv'⟩⟩ := h
  refine ⟨⟨v.map φ, ?_⟩, ⟨v'.map φ, ?_⟩⟩
  · have := hv.map φ
    rwa [HoArrow.map_id_arrow] at this
  · have := hv'.map φ
    rwa [HoArrow.map_id_arrow] at this

/-- The induced map of homotopy fibre products depends only on the three maps of the cospans. -/
theorem hoPullback.map_congr {A B C A' B' C' : SSet.{u}} {f : A ⟶ C} {g : B ⟶ C} {f' : A' ⟶ C'}
    {g' : B' ⟶ C'} {α α' : A ⟶ A'} {β β' : B ⟶ B'} {γ γ' : C ⟶ C'} (hf : f ≫ γ = α ≫ f')
    (hg : g ≫ γ = β ≫ g') (hα : α = α') (hβ : β = β') (hγ : γ = γ') :
    hoPullback.map α β γ hf hg =
      hoPullback.map α' β' γ' (by rw [← hα, ← hγ, hf]) (by rw [← hβ, ← hγ, hg]) := by
  subst hα hβ hγ
  rfl

/-- The induced maps of spaces of arrows compose. -/
theorem mapSpace.map_comp (φ : X ⟶ X') (ψ : X' ⟶ X'') (x y : (X _⦋0⦌) _⦋0⦌) :
    mapSpace.map φ x y ≫ mapSpace.map ψ _ _ = mapSpace.map (φ ≫ ψ) x y :=
  (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans
    (hoPullback.map_congr _ _ rfl (Category.comp_id _) (by ext : 1 <;> simp))

/-- Taking images of arrows of the homotopy category is compatible with composition of maps of
simplicial spaces. -/
theorem HoArrow.map_map (φ : X ⟶ X') (ψ : X' ⟶ X'') (u : HoArrow X) :
    (u.map φ).map ψ = u.map (φ ≫ ψ) := by
  obtain ⟨x, y, c⟩ := u
  obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective c
  change (⟨_, _, SSet.mapπ₀ (mapSpace.map ψ _ _) (SSet.mapπ₀ (mapSpace.map φ x y)
    (SSet.π₀.mk p))⟩ : HoArrow X'') = ⟨_, _, SSet.mapπ₀ (mapSpace.map (φ ≫ ψ) x y) (SSet.π₀.mk p)⟩
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  have h := congrArg (fun f => f.app (op ⦋0⦌) p) (mapSpace.map_comp φ ψ x y)
  exact congrArg (fun q => (⟨_, _, SSet.π₀.mk q⟩ : HoArrow X'')) h

end Functoriality

end HigherCat

namespace HigherCat

section Bisimplicial

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{u})}

/-- A map of bisimplicial spaces commutes with taking an edge of a simplex. -/
theorem edgeOf_map (φ : Y ⟶ Y') {n : ℕ} (ω : ((Y _⦋n⦌) _⦋0⦌) _⦋0⦌) (a b : Fin (n + 1)) :
    edgeOf Y' (((φ.app (op ⦋n⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) a b =
      ((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (edgeOf Y ω a b) :=
  (congrArg (fun f => (f.app (op ⦋0⦌)).app (op ⦋0⦌) ω)
    (φ.naturality (SimplexCategory.mkOfLe a (a ⊔ b) le_sup_left).op)).symm

/-- A map of bisimplicial spaces commutes with taking a triangle of a simplex. -/
theorem triangleOf_map (φ : Y ⟶ Y') {n : ℕ} (ω : ((Y _⦋n⦌) _⦋0⦌) _⦋0⦌) (a b c : Fin (n + 1)) :
    triangleOf Y' (((φ.app (op ⦋n⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) a b c =
      ((φ.app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (triangleOf Y ω a b c) :=
  (congrArg (fun f => (f.app (op ⦋0⦌)).app (op ⦋0⦌) ω)
    (φ.naturality (SimplexCategory.mkOfLeComp a (a ⊔ b) (a ⊔ b ⊔ c) le_sup_left
      le_sup_left).op)).symm

/-- Applying a simplicial operator of the first direction to an arrow commutes with a map of
bisimplicial spaces. -/
theorem HoArrow.map_map_op (φ : Y ⟶ Y') {n k : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) (u : HoArrow (Y _⦋n⦌)) :
    (u.map (φ.app (op ⦋n⦌))).map (Y'.map θ.op) = (u.map (Y.map θ.op)).map (φ.app (op ⦋k⦌)) := by
  rw [HoArrow.map_map, HoArrow.map_map]
  exact congrArg (fun f => u.map f) (φ.naturality θ.op).symm

variable (Y) in
/-- The six arrows that present an adjunction in a bisimplicial space `Y`, for arbitrary
triangles `sA, tA, …, sT, tT` and edges `eA, …, e₂` in place of those of a 4-simplex: arrows
`A`, `B`, `C`, `D`, `T`, `T'` of the homotopy category of `Y_{2,•}` with the given sources and
targets, with `T` and `T'` inverse to each other, such that four faces are identity arrows, the
two units and the two counits correspond under `T'`, and the two triangle composites, composed
with faces of `T` and of `T'`, are identity arrows. -/
def AdjunctionArrows (sA tA sB tB sC tC sD tD sT tT : ((Y _⦋2⦌) _⦋0⦌) _⦋0⦌)
    (eA eB eC eD e₁ e₂ : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌) : Prop :=
  ∃ A B C D T T' : HoArrow (Y _⦋2⦌),
    A.src = sA ∧ A.tgt = tA ∧
    B.src = sB ∧ B.tgt = tB ∧
    C.src = sC ∧ C.tgt = tC ∧
    D.src = sD ∧ D.tgt = tD ∧
    T.src = sT ∧ T.tgt = tT ∧
    HoArrow.IsComposite T T' (HoArrow.id T.src) ∧ HoArrow.IsComposite T' T (HoArrow.id T.tgt) ∧
    A.map (Y.δ 0) = HoArrow.id eA ∧ B.map (Y.δ 2) = HoArrow.id eB ∧
    C.map (Y.δ 2) = HoArrow.id eC ∧ D.map (Y.δ 0) = HoArrow.id eD ∧
    HoArrow.IsComposite (((T'.map (Y.δ 0)).map (Y.δ 1)).map (Y.σ 0)) (C.map (Y.δ 0))
      (A.map (Y.δ 2)) ∧
    HoArrow.IsComposite (T'.map (Y.δ 1)) (D.map (Y.δ 2)) (B.map (Y.δ 0)) ∧
    (∃ z : HoArrow (Y _⦋1⦌), HoArrow.IsComposite (A.map (Y.δ 1)) (B.map (Y.δ 1)) z ∧
      HoArrow.IsComposite (T.map (Y.δ 0)) z (HoArrow.id e₁)) ∧
    ∃ z : HoArrow (Y _⦋1⦌), HoArrow.IsComposite (C.map (Y.δ 1)) (D.map (Y.δ 1)) z ∧
      HoArrow.IsComposite z (T'.map (Y.δ 2)) (HoArrow.id e₂)

/-- A map of bisimplicial spaces sends arrows presenting an adjunction to arrows presenting an
adjunction between the images. -/
theorem AdjunctionArrows.map (φ : Y ⟶ Y')
    {sA tA sB tB sC tC sD tD sT tT : ((Y _⦋2⦌) _⦋0⦌) _⦋0⦌}
    {eA eB eC eD e₁ e₂ : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (h : AdjunctionArrows Y sA tA sB tB sC tC sD tD sT tT eA eB eC eD e₁ e₂) :
    AdjunctionArrows Y'
      (((φ.app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) sA)
      (((φ.app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) tA)
      (((φ.app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) sB)
      (((φ.app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) tB)
      (((φ.app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) sC)
      (((φ.app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) tC)
      (((φ.app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) sD)
      (((φ.app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) tD)
      (((φ.app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) sT)
      (((φ.app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) tT)
      (((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) eA)
      (((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) eB)
      (((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) eC)
      (((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) eD)
      (((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) e₁)
      (((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) e₂) := by
  obtain ⟨A, B, C, D, T, T', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hT, hT', hA, hB,
    hC, hD, hu, hv, ⟨z, hz, hz'⟩, ⟨z', hw, hw'⟩⟩ := h
  have hδ : ∀ (u : HoArrow (Y _⦋2⦌)) (i : Fin 3),
      (u.map (φ.app (op ⦋2⦌))).map (Y'.δ i) = (u.map (Y.δ i)).map (φ.app (op ⦋1⦌)) :=
    fun u i => HoArrow.map_map_op φ (SimplexCategory.δ i) u
  have hid : ∀ (u : HoArrow (Y _⦋2⦌)) (i : Fin 3) (e : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌),
      u.map (Y.δ i) = HoArrow.id e →
        (u.map (φ.app (op ⦋2⦌))).map (Y'.δ i) =
          HoArrow.id (((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) e) := by
    intro u i e hu
    rw [hδ, hu, HoArrow.map_id_arrow]
  refine ⟨A.map (φ.app (op ⦋2⦌)), B.map (φ.app (op ⦋2⦌)), C.map (φ.app (op ⦋2⦌)),
    D.map (φ.app (op ⦋2⦌)), T.map (φ.app (op ⦋2⦌)), T'.map (φ.app (op ⦋2⦌)),
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, hid A 0 eA hA, hid B 2 eB hB,
    hid C 2 eC hC, hid D 0 eD hD, ?_, ?_, ⟨z.map (φ.app (op ⦋1⦌)), ?_, ?_⟩,
    ⟨z'.map (φ.app (op ⦋1⦌)), ?_, ?_⟩⟩
  · have := hT.map (φ.app (op ⦋2⦌))
    rwa [HoArrow.map_id_arrow] at this
  · have := hT'.map (φ.app (op ⦋2⦌))
    rwa [HoArrow.map_id_arrow] at this
  · have := hu.map (φ.app (op ⦋1⦌))
    rw [hδ, hδ, hδ]
    have e1 : ((T'.map (Y.δ 0)).map (φ.app (op ⦋1⦌))).map (Y'.δ 1) =
        ((T'.map (Y.δ 0)).map (Y.δ 1)).map (φ.app (op ⦋0⦌)) :=
      HoArrow.map_map_op φ (SimplexCategory.δ 1) _
    have e2 : (((T'.map (Y.δ 0)).map (Y.δ 1)).map (φ.app (op ⦋0⦌))).map (Y'.σ 0) =
        (((T'.map (Y.δ 0)).map (Y.δ 1)).map (Y.σ 0)).map (φ.app (op ⦋1⦌)) :=
      HoArrow.map_map_op φ (SimplexCategory.σ 0) _
    rw [e1, e2]
    exact this
  · have := hv.map (φ.app (op ⦋1⦌))
    rw [hδ, hδ, hδ]
    exact this
  · have := hz.map (φ.app (op ⦋1⦌))
    rw [hδ, hδ]
    exact this
  · have := hz'.map (φ.app (op ⦋1⦌))
    rw [HoArrow.map_id_arrow] at this
    rw [hδ]
    exact this
  · have := hw.map (φ.app (op ⦋1⦌))
    rw [hδ, hδ]
    exact this
  · have := hw'.map (φ.app (op ⦋1⦌))
    rw [HoArrow.map_id_arrow] at this
    rw [hδ]
    exact this

/-- A map of bisimplicial spaces sends arrows presenting an adjunction on triangles and edges
of a 4-simplex to such arrows on the same triangles and edges of the image of the 4-simplex.
The triangles and edges that are used may be any. -/
theorem AdjunctionArrows.map_simplex (φ : Y ⟶ Y') (ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌)
    (sA tA sB tB sC tC sD tD sT tT : Fin 5 × Fin 5 × Fin 5) (eA eB eC eD e₁ e₂ : Fin 5 × Fin 5)
    (h : AdjunctionArrows Y
      (triangleOf Y ω sA.1 sA.2.1 sA.2.2) (triangleOf Y ω tA.1 tA.2.1 tA.2.2)
      (triangleOf Y ω sB.1 sB.2.1 sB.2.2) (triangleOf Y ω tB.1 tB.2.1 tB.2.2)
      (triangleOf Y ω sC.1 sC.2.1 sC.2.2) (triangleOf Y ω tC.1 tC.2.1 tC.2.2)
      (triangleOf Y ω sD.1 sD.2.1 sD.2.2) (triangleOf Y ω tD.1 tD.2.1 tD.2.2)
      (triangleOf Y ω sT.1 sT.2.1 sT.2.2) (triangleOf Y ω tT.1 tT.2.1 tT.2.2)
      (edgeOf Y ω eA.1 eA.2) (edgeOf Y ω eB.1 eB.2) (edgeOf Y ω eC.1 eC.2) (edgeOf Y ω eD.1 eD.2)
      (edgeOf Y ω e₁.1 e₁.2) (edgeOf Y ω e₂.1 e₂.2)) :
    AdjunctionArrows Y'
      (triangleOf Y' (((φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) sA.1 sA.2.1 sA.2.2)
      (triangleOf Y' (((φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) tA.1 tA.2.1 tA.2.2)
      (triangleOf Y' (((φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) sB.1 sB.2.1 sB.2.2)
      (triangleOf Y' (((φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) tB.1 tB.2.1 tB.2.2)
      (triangleOf Y' (((φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) sC.1 sC.2.1 sC.2.2)
      (triangleOf Y' (((φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) tC.1 tC.2.1 tC.2.2)
      (triangleOf Y' (((φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) sD.1 sD.2.1 sD.2.2)
      (triangleOf Y' (((φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) tD.1 tD.2.1 tD.2.2)
      (triangleOf Y' (((φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) sT.1 sT.2.1 sT.2.2)
      (triangleOf Y' (((φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) tT.1 tT.2.1 tT.2.2)
      (edgeOf Y' (((φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) eA.1 eA.2)
      (edgeOf Y' (((φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) eB.1 eB.2)
      (edgeOf Y' (((φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) eC.1 eC.2)
      (edgeOf Y' (((φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) eD.1 eD.2)
      (edgeOf Y' (((φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) e₁.1 e₁.2)
      (edgeOf Y' (((φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) e₂.1 e₂.2) := by
  simp only [triangleOf_map, edgeOf_map]
  exact h.map φ

/-- A map of bisimplicial spaces sends a 4-simplex with two edges isomorphic to `f` and to `g`
to a 4-simplex with the same two edges isomorphic to the images of `f` and of `g`, provided it
respects the given conditions on 4-simplices. -/
theorem exists_simplex_edges_map (φ : Y ⟶ Y') {cell : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌ → Prop}
    {cell' : ((Y' _⦋4⦌) _⦋0⦌) _⦋0⦌ → Prop}
    (hcell : ∀ ω, cell ω → cell' (((φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω))
    (a b c d : Fin 5) (f g : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌)
    (h : ∃ ω, cell ω ∧
      (∃ e : HoArrow (Y _⦋1⦌), e.IsIso ∧ e.src = f ∧ e.tgt = edgeOf Y ω a b) ∧
      ∃ e : HoArrow (Y _⦋1⦌), e.IsIso ∧ e.src = g ∧ e.tgt = edgeOf Y ω c d) :
    ∃ ω, cell' ω ∧
      (∃ e : HoArrow (Y' _⦋1⦌), e.IsIso ∧
        e.src = ((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f ∧ e.tgt = edgeOf Y' ω a b) ∧
      ∃ e : HoArrow (Y' _⦋1⦌), e.IsIso ∧
        e.src = ((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) g ∧ e.tgt = edgeOf Y' ω c d := by
  obtain ⟨ω, hω, ⟨e, he, hes, het⟩, ⟨e', he', hes', het'⟩⟩ := h
  refine ⟨_, hcell ω hω, ⟨e.map (φ.app (op ⦋1⦌)), he.map _, ?_, ?_⟩,
    ⟨e'.map (φ.app (op ⦋1⦌)), he'.map _, ?_, ?_⟩⟩
  · rw [HoArrow.src_map, hes]
  · rw [HoArrow.tgt_map, het, edgeOf_map]
  · rw [HoArrow.src_map, hes']
  · rw [HoArrow.tgt_map, het', edgeOf_map]

end Bisimplicial

section Degenerate

variable (Y : SimplicialObject (SimplicialObject SSet.{u}))

/-- The degenerate `n`-simplex of the first direction of a bisimplicial space on an object `x`,
a point of `Y_{0,0}`: for `n = 1` the identity 1-morphism of `x`. -/
def degenerateSimplex (n : ℕ) (x : ((Y _⦋0⦌) _⦋0⦌) _⦋0⦌) : ((Y _⦋n⦌) _⦋0⦌) _⦋0⦌ :=
  ((Y.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op).app (op ⦋0⦌)).app (op ⦋0⦌) x

/-- Every simplicial operator sends a degenerate simplex on `x` to the degenerate simplex
on `x`. -/
theorem map_degenerateSimplex {n k : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) (x : ((Y _⦋0⦌) _⦋0⦌) _⦋0⦌) :
    ((Y.map θ.op).app (op ⦋0⦌)).app (op ⦋0⦌) (degenerateSimplex Y n x) =
      degenerateSimplex Y k x := by
  have h : θ ≫ SimplexCategory.const ⦋n⦌ ⦋0⦌ 0 = SimplexCategory.const ⦋k⦌ ⦋0⦌ 0 :=
    SimplexCategory.isTerminalZero.hom_ext _ _
  have h' := congrArg (fun f => (f.app (op ⦋0⦌)).app (op ⦋0⦌) x)
    (Y.map_comp (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op θ.op)
  rw [← op_comp, h] at h'
  exact h'.symm

/-- The edges of a degenerate simplex are degenerate. -/
theorem edgeOf_degenerateSimplex {n : ℕ} (x : ((Y _⦋0⦌) _⦋0⦌) _⦋0⦌) (a b : Fin (n + 1)) :
    edgeOf Y (degenerateSimplex Y n x) a b = degenerateSimplex Y 1 x :=
  map_degenerateSimplex Y _ x

/-- The triangles of a degenerate simplex are degenerate. -/
theorem triangleOf_degenerateSimplex {n : ℕ} (x : ((Y _⦋0⦌) _⦋0⦌) _⦋0⦌) (a b c : Fin (n + 1)) :
    triangleOf Y (degenerateSimplex Y n x) a b c = degenerateSimplex Y 2 x :=
  map_degenerateSimplex Y _ x

/-- Identity arrows present an adjunction between triangles whose faces fit together: five
triangles `sA`, …, `sT` whose faces are the given edges `eA`, …, `e₂`, a common edge `u` for
the units and a common edge `c` for the counits. -/
theorem adjunctionArrows_of_faces (sA sB sC sD sT : ((Y _⦋2⦌) _⦋0⦌) _⦋0⦌)
    (eA eB eC eD e₁ e₂ u c : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌)
    (hA0 : ((Y.δ 0).app (op ⦋0⦌)).app (op ⦋0⦌) sA = eA)
    (hB2 : ((Y.δ 2).app (op ⦋0⦌)).app (op ⦋0⦌) sB = eB)
    (hC2 : ((Y.δ 2).app (op ⦋0⦌)).app (op ⦋0⦌) sC = eC)
    (hD0 : ((Y.δ 0).app (op ⦋0⦌)).app (op ⦋0⦌) sD = eD)
    (hTu : ((Y.σ 0).app (op ⦋0⦌)).app (op ⦋0⦌) (((Y.δ 1).app (op ⦋0⦌)).app (op ⦋0⦌)
      (((Y.δ 0).app (op ⦋0⦌)).app (op ⦋0⦌) sT)) = u)
    (hCu : ((Y.δ 0).app (op ⦋0⦌)).app (op ⦋0⦌) sC = u)
    (hAu : ((Y.δ 2).app (op ⦋0⦌)).app (op ⦋0⦌) sA = u)
    (hTc : ((Y.δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) sT = c)
    (hDc : ((Y.δ 2).app (op ⦋0⦌)).app (op ⦋0⦌) sD = c)
    (hBc : ((Y.δ 0).app (op ⦋0⦌)).app (op ⦋0⦌) sB = c)
    (hA1 : ((Y.δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) sA = e₁)
    (hB1 : ((Y.δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) sB = e₁)
    (hT0 : ((Y.δ 0).app (op ⦋0⦌)).app (op ⦋0⦌) sT = e₁)
    (hC1 : ((Y.δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) sC = e₂)
    (hD1 : ((Y.δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) sD = e₂)
    (hT2 : ((Y.δ 2).app (op ⦋0⦌)).app (op ⦋0⦌) sT = e₂) :
    AdjunctionArrows Y sA sA sB sB sC sC sD sD sT sT eA eB eC eD e₁ e₂ := by
  refine ⟨HoArrow.id sA, HoArrow.id sB, HoArrow.id sC, HoArrow.id sD, HoArrow.id sT,
    HoArrow.id sT, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, HoArrow.isComposite_id _,
    HoArrow.isComposite_id _, ?_, ?_, ?_, ?_, ?_, ?_, ⟨HoArrow.id e₁, ?_, ?_⟩,
    ⟨HoArrow.id e₂, ?_, ?_⟩⟩
  · rw [HoArrow.map_id_arrow, hA0]
  · rw [HoArrow.map_id_arrow, hB2]
  · rw [HoArrow.map_id_arrow, hC2]
  · rw [HoArrow.map_id_arrow, hD0]
  · rw [HoArrow.map_id_arrow, HoArrow.map_id_arrow, HoArrow.map_id_arrow, HoArrow.map_id_arrow,
      HoArrow.map_id_arrow, hTu, hCu, hAu]
    exact HoArrow.isComposite_id u
  · rw [HoArrow.map_id_arrow, HoArrow.map_id_arrow, HoArrow.map_id_arrow, hTc, hDc, hBc]
    exact HoArrow.isComposite_id c
  · rw [HoArrow.map_id_arrow, HoArrow.map_id_arrow, hA1, hB1]
    exact HoArrow.isComposite_id e₁
  · rw [HoArrow.map_id_arrow, hT0]
    exact HoArrow.isComposite_id e₁
  · rw [HoArrow.map_id_arrow, HoArrow.map_id_arrow, hC1, hD1]
    exact HoArrow.isComposite_id e₂
  · rw [HoArrow.map_id_arrow, hT2]
    exact HoArrow.isComposite_id e₂

/-- The degenerate triangle on an object presents an adjunction between the identity
1-morphism of the object and itself, with identity arrows. -/
theorem adjunctionArrows_degenerateSimplex (x : ((Y _⦋0⦌) _⦋0⦌) _⦋0⦌) :
    AdjunctionArrows Y (degenerateSimplex Y 2 x) (degenerateSimplex Y 2 x)
      (degenerateSimplex Y 2 x) (degenerateSimplex Y 2 x) (degenerateSimplex Y 2 x)
      (degenerateSimplex Y 2 x) (degenerateSimplex Y 2 x) (degenerateSimplex Y 2 x)
      (degenerateSimplex Y 2 x) (degenerateSimplex Y 2 x) (degenerateSimplex Y 1 x)
      (degenerateSimplex Y 1 x) (degenerateSimplex Y 1 x) (degenerateSimplex Y 1 x)
      (degenerateSimplex Y 1 x) (degenerateSimplex Y 1 x) := by
  have hδ : ∀ i : Fin 3, ((Y.δ i).app (op ⦋0⦌)).app (op ⦋0⦌) (degenerateSimplex Y 2 x) =
      degenerateSimplex Y 1 x := fun i => map_degenerateSimplex Y (SimplexCategory.δ i) x
  have hσ : ((Y.σ 0).app (op ⦋0⦌)).app (op ⦋0⦌) (((Y.δ 1).app (op ⦋0⦌)).app (op ⦋0⦌)
      (degenerateSimplex Y 1 x)) = degenerateSimplex Y 1 x :=
    (congrArg (((Y.σ 0).app (op ⦋0⦌)).app (op ⦋0⦌))
      (map_degenerateSimplex Y (SimplexCategory.δ 1) x)).trans
      (map_degenerateSimplex Y (SimplexCategory.σ 0) x)
  exact adjunctionArrows_of_faces Y _ _ _ _ _ _ _ _ _ _ _ (degenerateSimplex Y 1 x)
    (degenerateSimplex Y 1 x) (hδ 0) (hδ 2) (hδ 2) (hδ 0) ((hδ 0).symm ▸ hσ) (hδ 0) (hδ 2)
    (hδ 1) (hδ 2) (hδ 0) (hδ 1) (hδ 1) (hδ 0) (hδ 1) (hδ 1) (hδ 2)

/-- The degenerate 4-simplex on an object presents an adjunction, with identity arrows between
its triangles, whichever triangles and edges are used. -/
theorem adjunctionArrows_simplex_degenerateSimplex (x : ((Y _⦋0⦌) _⦋0⦌) _⦋0⦌)
    (sA tA sB tB sC tC sD tD sT tT : Fin 5 × Fin 5 × Fin 5) (eA eB eC eD e₁ e₂ : Fin 5 × Fin 5) :
    AdjunctionArrows Y
      (triangleOf Y (degenerateSimplex Y 4 x) sA.1 sA.2.1 sA.2.2)
      (triangleOf Y (degenerateSimplex Y 4 x) tA.1 tA.2.1 tA.2.2)
      (triangleOf Y (degenerateSimplex Y 4 x) sB.1 sB.2.1 sB.2.2)
      (triangleOf Y (degenerateSimplex Y 4 x) tB.1 tB.2.1 tB.2.2)
      (triangleOf Y (degenerateSimplex Y 4 x) sC.1 sC.2.1 sC.2.2)
      (triangleOf Y (degenerateSimplex Y 4 x) tC.1 tC.2.1 tC.2.2)
      (triangleOf Y (degenerateSimplex Y 4 x) sD.1 sD.2.1 sD.2.2)
      (triangleOf Y (degenerateSimplex Y 4 x) tD.1 tD.2.1 tD.2.2)
      (triangleOf Y (degenerateSimplex Y 4 x) sT.1 sT.2.1 sT.2.2)
      (triangleOf Y (degenerateSimplex Y 4 x) tT.1 tT.2.1 tT.2.2)
      (edgeOf Y (degenerateSimplex Y 4 x) eA.1 eA.2)
      (edgeOf Y (degenerateSimplex Y 4 x) eB.1 eB.2)
      (edgeOf Y (degenerateSimplex Y 4 x) eC.1 eC.2)
      (edgeOf Y (degenerateSimplex Y 4 x) eD.1 eD.2)
      (edgeOf Y (degenerateSimplex Y 4 x) e₁.1 e₁.2)
      (edgeOf Y (degenerateSimplex Y 4 x) e₂.1 e₂.2) := by
  simp only [triangleOf_degenerateSimplex, edgeOf_degenerateSimplex]
  exact adjunctionArrows_degenerateSimplex Y x

/-- The degenerate 4-simplex on an object `x` has all its edges isomorphic, by identity arrows,
to the identity 1-morphism of `x`. -/
theorem exists_simplex_edges_degenerateSimplex {cell : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌ → Prop}
    (x : ((Y _⦋0⦌) _⦋0⦌) _⦋0⦌) (hcell : cell (degenerateSimplex Y 4 x)) (a b c d : Fin 5) :
    ∃ ω, cell ω ∧
      (∃ e : HoArrow (Y _⦋1⦌), e.IsIso ∧ e.src = degenerateSimplex Y 1 x ∧
        e.tgt = edgeOf Y ω a b) ∧
      ∃ e : HoArrow (Y _⦋1⦌), e.IsIso ∧ e.src = degenerateSimplex Y 1 x ∧
        e.tgt = edgeOf Y ω c d :=
  ⟨_, hcell, ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, (edgeOf_degenerateSimplex Y x a b).symm⟩,
    ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, (edgeOf_degenerateSimplex Y x c d).symm⟩⟩

end Degenerate

end HigherCat

namespace HigherCat

section OfBisimplicial

variable {N : ℕ}

/-- The functor sending a multi-index of length `N` to the pair of its entries at the places
`i` and `j`. -/
def pairIndexFunctor (i j : Fin N) :
    (Fin N → SimplexCategory) ⥤ SimplexCategory × SimplexCategory :=
  Functor.prod' (Pi.eval (fun _ : Fin N => SimplexCategory) i)
    (Pi.eval (fun _ : Fin N => SimplexCategory) j)

/-- A bisimplicial space `Y` regarded as an n-uple simplicial space that varies in the places
`i` and `j` only: its level at a multi-index `k` is `Y_{k i, k j}`. -/
def NUpleSimplicialSpace.ofBisimplicial (i j : Fin N)
    (Y : SimplicialObject (SimplicialObject SSet.{u})) : NUpleSimplicialSpace.{u} N :=
  (pairIndexFunctor i j).op ⋙ (prodOpEquiv SimplexCategory).functor ⋙ Functor.uncurry.obj Y

/-- Restricting the n-uple simplicial space of a bisimplicial space `Y` along a functor on pairs
of simplices that is a section of the pairing functor, up to isomorphism, gives `Y` back. -/
noncomputable def NUpleSimplicialSpace.ofBisimplicialIso (i j : Fin N)
    (G : SimplexCategory × SimplexCategory ⥤ (Fin N → SimplexCategory))
    (e : G ⋙ pairIndexFunctor i j ≅ 𝟭 _) (Y : SimplicialObject (SimplicialObject SSet.{u})) :
    Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙ G.op ⋙
      NUpleSimplicialSpace.ofBisimplicial i j Y) ≅ Y :=
  Functor.curry.mapIso
    (Functor.isoWhiskerLeft (prodOpEquiv SimplexCategory).inverse
        (Functor.isoWhiskerRight (NatIso.op e).symm
          ((prodOpEquiv SimplexCategory).functor ⋙ Functor.uncurry.obj Y)) ≪≫
      Functor.isoWhiskerRight (prodOpEquiv SimplexCategory).counitIso (Functor.uncurry.obj Y)) ≪≫
    (Functor.currying.unitIso.app Y).symm

end OfBisimplicial

end HigherCat
