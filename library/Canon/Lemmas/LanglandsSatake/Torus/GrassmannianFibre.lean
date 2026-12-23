import Canon.Lemmas.LanglandsStatement.SatakeTorus.FibreDivisor

/-!
# Rational points of the Beilinson–Drinfeld Grassmannian of a torus over a tuple

The value at `k` of the Beilinson–Drinfeld Grassmannian is formed over the spectrum of the algebra
`k`, which is a terminal scheme over `k`.  Over a rational tuple `x` it is the set of classes of
torsors on the curve trivialised off the entries of `x`, and taking divisors identifies it with
the cocharacter-valued divisors supported there.

## Main results

* `LanglandsSatake.algebraFibreEquiv`: the fibre of the projection over a rational tuple.
* `LanglandsSatake.existsUnique_isTorusDivisor_point`: a point has one divisor.
* `LanglandsSatake.bijective_pointDivisor`: divisors identify the fibre with the supported ones.
-/

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace LanglandsSatake

open AlgebraicGeometry.BeilinsonDrinfeld LanglandsStatement

section Points

variable {k : CommRingCat.{u}} {X : Over (Spec k)} [IsSeparated X.hom]
  {G : Over (Spec k)} [GrpObj G] {I : Type u} [Finite I] {T T' : Over (Spec k)}

omit [GrpObj G] in
/-- After a change of test scheme the complement of the graphs is the preimage of the old one. -/
theorem preimage_offGraphs_comp (f : T' ⟶ T) (x : T ⟶ power X I) :
    (X ◁ f).left ⁻¹ᵁ offGraphs x = offGraphs (f ≫ x) := by
  let := Fintype.ofFinite I
  rw [offGraphs, offGraphs, ClassicalLanglands.preimage_graphsComplementOpens,
    funext (coord_comp f x)]

/-- Isomorphic test schemes have the same points of the Grassmannian. -/
def pointCongr (e : T' ≅ T) : Point X G I T ≃ Point X G I T' where
  toFun a := a.map e.hom
  invFun a := a.map e.inv
  left_inv a := (a.map_map _ _).trans ((congrArg (a.map ·) e.inv_hom_id).trans a.map_id)
  right_inv a := (a.map_map _ _).trans ((congrArg (a.map ·) e.hom_inv_id).trans a.map_id)

/-- The points over a given tuple are the classes of torsors trivialised off its graphs. -/
def pointsOverEquiv (x : T ⟶ power X I) :
    {a : Point X G I T // a.x = x} ≃
      TrivialisedTorsor.Class G (openInclusion (offGraphs x)) where
  toFun a := a.1.cls.pullbackOpen (𝟙 _) (congrArg offGraphs a.2).ge
  invFun c := ⟨⟨x, c⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨y, c⟩, h⟩
    obtain rfl : y = x := h
    exact Subtype.ext (congrArg (Point.mk y) (TrivialisedTorsor.Class.pullbackOpen_id c le_rfl))
  right_inv c := TrivialisedTorsor.Class.pullbackOpen_id c le_rfl

/-- The points over a terminal scheme `T` above a tuple are the classes on the product with a
scheme isomorphic to it. -/
def fibreEquiv (e : T ≅ T') (x : T' ⟶ power X I) :
    {a : Point X G I T // e.inv ≫ a.x = x} ≃
      TrivialisedTorsor.Class G (openInclusion (offGraphs x)) :=
  ((pointCongr e.symm).subtypeEquiv fun _ => Iff.rfl).trans (pointsOverEquiv x)

/-- The comparison of the fibres is inverse image. -/
theorem fibreEquiv_apply (e : T ≅ T') (a : Point X G I T) :
    fibreEquiv e (e.inv ≫ a.x) ⟨a, rfl⟩ =
      a.cls.pullbackOpen (X ◁ e.inv) (offGraphs_comp_le _ a.x) :=
  TrivialisedTorsor.Class.pullbackOpen_id _ le_rfl

end Points

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {I : Type u} [Finite I] {T : Over (Spec (CommRingCat.of k))}

omit [IsSeparated X.hom] in
/-- The inclusion of the curve, followed by a change of test scheme. -/
theorem toProd_comp_whiskerLeft (f : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ T) :
    toProd X ≫ X ◁ f = lift (𝟙 X) (toUnit X ≫ f) :=
  lift_whiskerLeft _ _ _

/-- The complement of the entries, read on another test scheme. -/
theorem offEntries_comp (f : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ T) (x : T ⟶ power X I) :
    offEntries (f ≫ x) = (lift (𝟙 X) (toUnit X ≫ f)).left ⁻¹ᵁ offGraphs x := by
  rw [← toProd_comp_whiskerLeft, Over.comp_left, Scheme.Hom.comp_preimage,
    preimage_offGraphs_comp]

section Class

variable {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- A class pulled back to the curve through another test scheme is its direct restriction. -/
theorem pullbackOpen_toProd (f : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ T)
    {x : T ⟶ power X I} (c : TrivialisedTorsor.Class G (openInclusion (offGraphs x))) :
    (c.pullbackOpen (X ◁ f) (offGraphs_comp_le f x)).pullbackOpen (toProd X)
        (le_rfl : offEntries (f ≫ x) ≤ _) =
      (c.pullbackOpen (lift (𝟙 X) (toUnit X ≫ f)) le_rfl).pullbackOpen (𝟙 X)
        (offEntries_comp f x).le := by
  refine (TrivialisedTorsor.Class.pullbackOpen_pullbackOpen _ _ _ _ _).trans ?_
  refine Eq.trans ?_ (TrivialisedTorsor.Class.pullbackOpen_pullbackOpen _ _ _ _ _).symm
  exact TrivialisedTorsor.Class.pullbackOpen_congr _
    ((toProd_comp_whiskerLeft f).trans (Category.id_comp _).symm) _

end Class

section Divisor

variable [IsIntegral X.left] [IsLocallyNoetherian X.left] {M : Type u} [AddCommGroup M]

omit [IsSeparated X.hom] in
/-- The divisor does not see an equality of the opens of trivialisation. -/
theorem isTorusDivisor_pullbackOpen_id {U U' : X.left.Opens}
    (c : TrivialisedTorsor.Class (torusScheme k M) (openInclusion U)) (h : U' = U)
    (D : (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) →₀ (M →+ ℤ)) :
    IsTorusDivisor (c.pullbackOpen (𝟙 X) h.le) D ↔ IsTorusDivisor c D := by
  subst h
  exact Iff.of_eq (congrArg (IsTorusDivisor · D)
    (TrivialisedTorsor.Class.pullbackOpen_id c le_rfl))

/-- The divisor of a class in the fibre, read on another test scheme. -/
theorem hasDivisor_pullbackOpen (f : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ T)
    {x : T ⟶ power X I}
    (c : TrivialisedTorsor.Class (torusScheme k M) (openInclusion (offGraphs x)))
    (D : (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) →₀ (M →+ ℤ)) :
    TorusFibre.HasDivisor (x := f ≫ x) (c.pullbackOpen (X ◁ f) (offGraphs_comp_le f x)) D ↔
      IsTorusDivisor (c.pullbackOpen (lift (𝟙 X) (toUnit X ≫ f)) le_rfl) D := by
  refine Iff.trans ?_ (isTorusDivisor_pullbackOpen_id
    (c.pullbackOpen (lift (𝟙 X) (toUnit X ≫ f)) le_rfl) (offEntries_comp f x) D)
  exact Iff.of_eq (congrArg (IsTorusDivisor · D) (pullbackOpen_toProd f c))

/-- The comparison of fibres respects divisors. -/
theorem hasDivisor_fibreEquiv (e : T ≅ Over.mk (𝟙 (Spec (CommRingCat.of k))))
    (a : Point X (torusScheme k M) I T)
    (D : (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) →₀ (M →+ ℤ)) :
    TorusFibre.HasDivisor (fibreEquiv e (e.inv ≫ a.x) ⟨a, rfl⟩) D ↔
      IsTorusDivisor (a.cls.pullbackOpen (lift (𝟙 X) (toUnit X ≫ e.inv)) le_rfl) D :=
  (Iff.of_eq (congrArg (TorusFibre.HasDivisor · D) (fibreEquiv_apply e a))).trans
    (hasDivisor_pullbackOpen e.inv a.cls D)

end Divisor

/-- The spectrum of the algebra `k` is the base. -/
def algSpecBaseIso : ((algSpec (CommRingCat.of k)).rightOp.obj (CommAlgCat.of k k)).unop ≅
    Over.mk (𝟙 (Spec (CommRingCat.of k))) :=
  Over.isoMk (Iso.refl (Spec (CommRingCat.of k))) <| by
    change 𝟙 _ ≫ 𝟙 _ = Spec.map (CommRingCat.ofHom (algebraMap k k))
    rw [Category.id_comp, show CommRingCat.ofHom (algebraMap k k) = 𝟙 (CommRingCat.of k) from rfl,
      Spec.map_id]

section Fibre

variable {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- The rational tuple under a point with values in `k`. -/
abbrev pointTuple (a : (grassmannian X G I).obj (CommAlgCat.of k k)) :
    Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X I :=
  algSpecBaseIso.inv ≫ Point.x a

/-- The fibre of the projection at a rational tuple, among the points with values in `k`, is the
set of classes of torsors on `X × Spec k` trivialised off the graphs of the tuple. -/
def algebraFibreEquiv (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X I) :
    {a : (grassmannian X G I).obj (CommAlgCat.of k k) // pointTuple a = x} ≃
      TrivialisedTorsor.Class G (openInclusion (offGraphs x)) :=
  fibreEquiv algSpecBaseIso x

/-- A point lies over a rational tuple exactly when the projection takes it to that tuple. -/
theorem pointTuple_eq_iff (a : (grassmannian X G I).obj (CommAlgCat.of k k))
    (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X I) :
    pointTuple a = x ↔
      (proj X G I).app (CommAlgCat.of k k) a = ULift.up (algSpecBaseIso.hom ≫ x) :=
  (Iso.inv_comp_eq _).trans ⟨congrArg ULift.up, congrArg ULift.down⟩

/-- The class on the curve of a point with values in `k`: restriction along `X ≅ X × Spec k`. -/
abbrev curveClass (a : (grassmannian X G I).obj (CommAlgCat.of k k)) :
    TrivialisedTorsor.Class G (openInclusion
      ((lift (𝟙 X) (toUnit X ≫ algSpecBaseIso.inv)).left ⁻¹ᵁ offGraphs (Point.x a))) :=
  (Point.cls a).pullbackOpen (lift (𝟙 X) (toUnit X ≫ algSpecBaseIso.inv)) le_rfl

end Fibre

section Bijection

variable [IsAlgClosed k] [SmoothOfRelativeDimension 1 X.hom] [IsIntegral X.left]
  [IsLocallyNoetherian X.left] {M : Type u} [AddCommGroup M] [Module.Free ℤ M]

/-- **A point with values in `k` has exactly one divisor.** -/
theorem existsUnique_isTorusDivisor_point
    (a : (grassmannian X (torusScheme k M) I).obj (CommAlgCat.of k k)) :
    ∃! D, IsTorusDivisor (curveClass a) D :=
  (existsUnique_congr fun D => hasDivisor_fibreEquiv algSpecBaseIso a D).1
    (existsUnique_hasDivisor _)

/-- The divisor of a point is supported on the entries of its tuple. -/
theorem mem_entryDivisors_of_isTorusDivisor_point
    (a : (grassmannian X (torusScheme k M) I).obj (CommAlgCat.of k k))
    (D : (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) →₀ (M →+ ℤ))
    (h : IsTorusDivisor (curveClass a) D) : D ∈ entryDivisors M (pointTuple a) :=
  mem_entryDivisors_of_hasDivisor _ D ((hasDivisor_fibreEquiv algSpecBaseIso a D).2 h)

variable [Module.Finite ℤ M]

/-- **Every divisor supported on the entries of a rational tuple is that of exactly one point
over it.** -/
theorem existsUnique_point_isTorusDivisor
    (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X I)
    (D : (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) →₀ (M →+ ℤ))
    (hD : D ∈ entryDivisors M x) :
    ∃! a : {a : (grassmannian X (torusScheme k M) I).obj (CommAlgCat.of k k) // pointTuple a = x},
      IsTorusDivisor (curveClass a.1) D := by
  refine ((algebraFibreEquiv x).existsUnique_congr fun {a} => ?_).2
    (existsUnique_of_mem_entryDivisors D hD)
  obtain ⟨a, rfl⟩ := a
  exact (hasDivisor_fibreEquiv algSpecBaseIso a D).symm

/-- **The fibre over a rational tuple is in bijection with the divisors supported on its
entries**, each point going to its divisor. -/
theorem bijective_pointDivisor (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X I) :
    ∃ f : {a : (grassmannian X (torusScheme k M) I).obj (CommAlgCat.of k k) //
          pointTuple a = x} →
        ↥(entryDivisors M x),
      Function.Bijective f ∧ ∀ a, IsTorusDivisor (curveClass a.1) (f a).1 := by
  choose D hD huniq using fun a : {a : (grassmannian X (torusScheme k M) I).obj
    (CommAlgCat.of k k) // pointTuple a = x} => existsUnique_isTorusDivisor_point a.1
  refine ⟨fun a => ⟨D a, a.2 ▸ mem_entryDivisors_of_isTorusDivisor_point a.1 _ (hD a)⟩,
    ⟨fun a b h => ?_, fun d => ?_⟩, hD⟩
  · obtain ⟨c, -, hc⟩ := existsUnique_point_isTorusDivisor x (D a)
      (a.2 ▸ mem_entryDivisors_of_isTorusDivisor_point a.1 _ (hD a))
    have hab : D a = D b := congrArg Subtype.val h
    exact (hc a (hD a)).trans (hc b (hab.symm ▸ hD b)).symm
  · obtain ⟨a, ha, -⟩ := existsUnique_point_isTorusDivisor x d.1 d.2
    exact ⟨a, Subtype.ext (huniq a _ ha).symm⟩

end Bijection

end LanglandsSatake
