/-
Paths lifted up to homotopy along a map with a section up to homotopy.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Topology.Connected.PathConnected

/-!
# Paths lifted up to homotopy

Let a map from a path-connected space have a section up to homotopy.  Then every path between two
values of the map is, up to homotopy, the image of a path between the given points: the map is full
on fundamental groupoids.

## Main results

* `CategoryTheory.Functor.exists_map_eq_of_section`: the statement for functors of groupoids.
* `ContinuousMap.exists_map_homotopic`: the statement for paths.
-/

open CategoryTheory Topology

/-- **A functor of groupoids with a section up to isomorphism is full** if its source is
connected. -/
theorem CategoryTheory.Functor.exists_map_eq_of_section {C D : Type*} [Groupoid C] [Groupoid D]
    (F : C ⥤ D) (S : D ⥤ C) (η : S ⋙ F ⟶ 𝟭 D) (hC : ∀ x y : C, Nonempty (x ⟶ y)) {x y : C}
    (α : F.obj x ⟶ F.obj y) : ∃ γ : x ⟶ y, F.map γ = α := by
  have h : ∀ z : C, ∃ u : S.obj (F.obj z) ⟶ z, F.map u = η.app (F.obj z) := fun z => by
    obtain ⟨w⟩ := hC (S.obj (F.obj z)) z
    let δ : F.obj z ⟶ F.obj z := Groupoid.inv (F.map w) ≫ η.app (F.obj z)
    refine ⟨S.map δ ≫ w, ?_⟩
    have h1 : F.map (S.map δ) ≫ η.app (F.obj z) = η.app (F.obj z) ≫ δ := η.naturality δ
    have h2 : F.map (S.map δ) = η.app (F.obj z) ≫ δ ≫ Groupoid.inv (η.app (F.obj z)) := by
      rw [← Category.assoc, ← h1, Category.assoc]
      simp
    rw [F.map_comp, h2]
    simp [δ]
  obtain ⟨u, hu⟩ := h x
  obtain ⟨v, hv⟩ := h y
  refine ⟨Groupoid.inv u ≫ S.map α ≫ v, ?_⟩
  have h1 : F.map (S.map α) ≫ η.app (F.obj y) = η.app (F.obj x) ≫ α := η.naturality α
  rw [F.map_comp, F.map_comp, hv, h1, ← hu, ← Category.assoc, ← F.map_comp]
  simp

/-- **Paths lifted up to homotopy.**  A map from a path-connected space which has a section up to
homotopy reaches every path between two of its values, up to homotopy. -/
theorem ContinuousMap.exists_map_homotopic {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] {f : C(X, Y)} {s : C(Y, X)} (h : (f.comp s).Homotopic (.id Y)) {x y : X}
    (α : Path (f x) (f y)) : ∃ γ : Path x y, (γ.map f.continuous).Homotopic α := by
  obtain ⟨H⟩ := h
  obtain ⟨γ, hγ⟩ := (FundamentalGroupoid.map f).exists_map_eq_of_section (FundamentalGroupoid.map s)
    (eqToHom (FundamentalGroupoid.map_comp f s).symm ≫
      FundamentalGroupoidFunctor.homotopicMapsNatIso H ≫ eqToHom FundamentalGroupoid.map_id)
    (fun a b => ⟨Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath a.as b.as)⟩)
    (x := ⟨x⟩) (y := ⟨y⟩) (Path.Homotopic.Quotient.mk α)
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
  exact ⟨γ, Path.Homotopic.Quotient.eq.1 hγ⟩
