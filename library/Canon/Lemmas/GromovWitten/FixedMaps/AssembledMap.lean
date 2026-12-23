/-
Natural representations of a torus on the fixed stable maps with a numbered graph.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.VectorLimit
import Canon.Lemmas.GromovWitten.FixedMaps.GluingMap
import Canon.Lemmas.GromovWitten.FixedMaps.TorusBundle

/-!
# Natural representations of a torus

The stable maps that a torus fixes and that have one numbered graph are put together from the curves
at its vertices.  Such a map has vector spaces on which the torus acts, such as the deformations of
its domain.  They form a bundle over the product of the moduli spaces of the curves.

## Main definitions

* `GromovWitten.FixedMaps.AssembledMap`: the maps, with their parts; `AssembledMap.Iso`: their
  isomorphisms.
* `GromovWitten.FixedMaps.AssembledMap.extend`: maps of the curves at the vertices, extended to the
  domains.
* `GromovWitten.FixedMaps.NaturalRepresentation`: a representation of the torus for every map.
* `GromovWitten.FixedMaps.NaturalRepresentation.moving`: the part that the torus moves.
* `GromovWitten.FixedMaps.TorusBundle.HasFibres`: the bundle of these representations.

## Main result

* `GromovWitten.FixedMaps.TorusBundle.HasFibres.moving`
-/

open Filter GromovWitten.TorusKnotBrane
open StableMappingClass.Moduli (IsNodalIso)

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d h n a b e : ℕ}

/-- A stable map that is **put together along a numbered graph**, with its parts. -/
structure AssembledMap (Γ : FixedGraph g d h a b e) (m : Fin n → Fin a ⊕ Fin b) where
  /-- The curves at the vertices. -/
  part : ∀ v, StableNodalCurve (Γ.genus v) (numPoints Γ m v)
  /-- The stable map. -/
  map : StableMap g (h + n) d
  /-- The curves of the vertices in the domain. -/
  curve : ∀ v, (part v).carrier → map.curve.carrier
  /-- The covers in the domain. -/
  cover : Fin e → OnePoint ℂ → map.curve.carrier
  isAssembly : IsAssembly Γ m part map curve cover

variable {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}

namespace AssembledMap

variable (A D : AssembledMap Γ m) (h : ∀ v, (A.part v).carrier → (D.part v).carrier)

/-- Maps of the curves at the vertices, **extended to the domains** by the identity on the
covers. -/
def extend (x : A.map.curve.carrier) : D.map.curve.carrier :=
  Sum.elim (fun p => D.curve p.1 (h p.1 p.2)) (fun p => D.cover p.1 p.2)
    ((Equiv.ofBijective _ A.isAssembly.bijective).symm x)

theorem extend_curve {v : Fin a ⊕ Fin b} (hv : ¬ IsPoint Γ m v) (x : (A.part v).carrier) :
    A.extend D h (A.curve v x) = D.curve v (h v x) :=
  congrArg (Sum.elim _ _) ((Equiv.ofBijective _ A.isAssembly.bijective).symm_apply_apply
    (.inl ⟨⟨v, hv⟩, x⟩))

theorem extend_cover (k : Fin e) (z : OnePoint ℂ) :
    A.extend D h (A.cover k z) = D.cover k z :=
  congrArg (Sum.elim _ _) ((Equiv.ofBijective _ A.isAssembly.bijective).symm_apply_apply
    (.inr (k, z)))

end AssembledMap

/-- An **isomorphism** of stable maps that are put together along the same numbered graph: it
respects the covers and comes from isomorphisms of the curves at the vertices. -/
structure AssembledMap.Iso (A A' : AssembledMap Γ m) where
  /-- The isomorphism of the domains. -/
  domain : RiemannSurface.Biholomorph A.map.curve.carrier A'.map.curve.carrier
  /-- The isomorphisms of the curves at the vertices. -/
  part : ∀ v, RiemannSurface.Biholomorph (A.part v).carrier (A'.part v).carrier
  isIso : A.map.IsIso A'.map domain
  isNodalIso : ∀ v, IsNodalIso (A.part v) (A'.part v) (part v)
  domain_curve : ∀ v, ¬ IsPoint Γ m v → ∀ x,
    domain.toEquiv (A.curve v x) = A'.curve v ((part v).toEquiv x)
  domain_cover : ∀ k z, domain.toEquiv (A.cover k z) = A'.cover k z

variable (Γ m) in
/-- A **natural representation of the torus**: a vector space for every stable map that is put
together along a numbered graph, with an endomorphism by which the torus acts, a linear map for
every isomorphism of such maps, and a convergence of vectors over converging maps. -/
structure NaturalRepresentation where
  /-- The vector space of a map. -/
  space : AssembledMap Γ m → Type
  [addCommGroup : ∀ A, AddCommGroup (space A)]
  [module : ∀ A, Module ℂ (space A)]
  /-- The action of the torus. -/
  action : ∀ A, Module.End ℂ (space A)
  /-- The linear map of an isomorphism. -/
  map : ∀ {A A' : AssembledMap Γ m}, A.Iso A' → space A →ₗ[ℂ] space A'
  map_action : ∀ {A A' : AssembledMap Γ m} (I : A.Iso A') (x : space A),
    map I (action A x) = action A' (map I x)
  /-- The convergence of vectors over maps `D k` to a vector over a map `A`, if the curves at the
  vertices `v` of the `D k` tend to those of `A` by maps `h v k`. -/
  TendsTo : ∀ {A : AssembledMap Γ m} {D : ℕ → AssembledMap Γ m},
    (∀ v k, (A.part v).carrier → ((D k).part v).carrier) → (∀ k, space (D k)) → space A → Prop

namespace NaturalRepresentation

variable (E : NaturalRepresentation Γ m)

instance (A : AssembledMap Γ m) : AddCommGroup (E.space A) :=
  E.addCommGroup A

instance (A : AssembledMap Γ m) : Module ℂ (E.space A) :=
  E.module A

/-- The **part that the torus moves**: the range of its action.  If this is diagonalisable, it is
the sum of the spaces of the weights that are not `0`. -/
def moving : NaturalRepresentation Γ m where
  space A := LinearMap.range (E.action A)
  action A := (E.action A).rangeRestrict ∘ₗ Submodule.subtype _
  map {A A'} I := (E.map I).restrict (by
    rintro _ ⟨x, rfl⟩
    exact ⟨E.map I x, (E.map_action I x).symm⟩)
  map_action I x := Subtype.ext (E.map_action I x)
  TendsTo h x x₀ := E.TendsTo h (fun k => (x k).1) x₀.1

end NaturalRepresentation

namespace TorusBundle

/-- The torus bundle `B` **is the bundle of the representations** `E`: linear isomorphisms of these
and the fibres of `B` respect the torus, the isomorphisms of the maps and the convergence of
vectors.  So `E` determines `B` up to isomorphism (`TorusBundle.HasFibres.exists_isIso`). -/
def HasFibres (B : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m))
    (E : NaturalRepresentation Γ m) : Prop :=
  ∃ ε : ∀ A, E.space A ≃ₗ[ℂ] B.fibre A.part,
    (∀ A x, ε A (E.action A x) = B.torusAction A.part (ε A x)) ∧
    (∀ {A A' : AssembledMap Γ m} (I : A.Iso A') (x : E.space A),
      ε A' (E.map I x) = B.map I.part I.isNodalIso (ε A x)) ∧
    ∀ {A : AssembledMap Γ m} {D : ℕ → AssembledMap Γ m}
      {h : ∀ v k, (A.part v).carrier → ((D k).part v).carrier},
      (∀ v, IsNearLimit (A.part v) (fun k => (D k).part v) (h v)) →
        ∀ (x : ∀ k, E.space (D k)) (x₀ : E.space A),
          E.TendsTo h x x₀ ↔ B.TendsToVector h (fun k => ε (D k) (x k)) (ε A x₀)

variable {B : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m)}
  {E : NaturalRepresentation Γ m}

/-- The bundle of the moving parts. -/
theorem HasFibres.moving (hB : B.HasFibres E) : B.moving.HasFibres E.moving := by
  classical
  obtain ⟨ε, h1, h2, h3⟩ := hB
  have h4 (A x i) : ε A (E.action A x) i = B.weight i • ε A x i := congrFun (h1 A x) i
  let δ (A : AssembledMap Γ m) : E.moving.space A →ₗ[ℂ] B.moving.fibre A.part :=
    B.project A.part _ ∘ₗ (ε A).toLinearMap ∘ₗ Submodule.subtype _
  have h5 (A x) : B.extend A.part _ (δ A x) = ε A x.1 := extend_project fun i hi => by
    obtain ⟨_, x, rfl⟩ := x
    exact (h4 A x i).trans (by rw [not_not.1 hi, zero_smul])
  refine ⟨fun A => .ofBijective (δ A) ⟨fun x y h => Subtype.ext ((ε A).injective ?_), fun q => ?_⟩,
    fun A x => funext fun i => h4 A x.1 i.1, fun I x => funext fun i => congrFun (h2 I x.1) i.1,
    fun {A D _} H x x₀ => (h3 H _ _).trans ?_⟩
  · rw [← h5, ← h5, h]
  · refine ⟨⟨E.action A ((ε A).symm (B.extend A.part (B.weight · ≠ 0) fun i =>
      (B.weight i.1)⁻¹ • q i)), LinearMap.mem_range_self _ _⟩,
        funext fun i => (h4 A _ i.1).trans ?_⟩
    rw [LinearEquiv.apply_symm_apply, extend_of_pos i.2]
    exact smul_inv_smul₀ i.2 _
  · rw [← tendsToVector_extend_iff]
    exact iff_of_eq (congrArg₂ _ (funext fun k => (h5 (D k) (x k)).symm) (h5 A x₀).symm)

end TorusBundle

end GromovWitten.FixedMaps
