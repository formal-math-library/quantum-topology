import Canon.LanglandsStatement.SatakeFunctor.GrassmannianPoint.Gerbe

/-!
# Identifications of punctured discs

## Main results

* `LanglandsStatement.PuncturedDiscData.isIso_of_map`: maps with the same points and punctures.
* `LanglandsStatement.isIso_tupleDiscHom`, `LanglandsStatement.isIso_tupleHom`: the discs around
  tuples over isomorphic algebras, and those of nodes.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands

namespace LanglandsStatement

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- A map of punctured discs over an isomorphism of algebras that keeps the points and reaches the
punctured ones is an isomorphism. -/
theorem PuncturedDiscData.isIso_of_map {D D' : PuncturedDiscData X} (f : D ⟶ D') [IsIso f.map]
    (h : ∀ p ∈ D.points, testHom f.map ≫ p ∈ D'.points)
    (h' : ∀ q ∈ D'.punctured, ∃ p ∈ D.punctured, testHom f.map ≫ p = q) : IsIso f := by
  have hinv (p : testScheme D.algebra ⟶ X) : testHom (inv f.map) ≫ testHom f.map ≫ p = p := by
    rw [← Category.assoc, ← PuncturedDiscData.testHom_comp, IsIso.hom_inv_id,
      PuncturedDiscData.testHom_id, Category.id_comp]
  refine ⟨⟨inv f.map, fun p hp => ⟨_, h p hp, hinv p⟩, fun q hq => ?_⟩, ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := h' q hq
    exact Or.inl (by rwa [hinv])
  · exact PuncturedDiscData.Hom.ext (IsIso.hom_inv_id f.map)
  · exact PuncturedDiscData.Hom.ext (IsIso.inv_hom_id f.map)

variable {ι : Type} [Finite ι]

/-- Along an isomorphism of algebras the discs around a tuple are identified. -/
instance isIso_tupleDiscHom {R R' : CommAlgCat.{u} k} {x : ι → (testScheme R ⟶ X)}
    {x' : ι → (testScheme R' ⟶ X)} (f : R ⟶ R') [IsIso f] (h : ∀ i, x' i = testHom f ≫ x i)
    {s : Set ι} : IsIso (tupleDiscHom f h (subset_refl s)) := by
  have : IsIso (tupleDiscHom f h (subset_refl s)).map := ‹IsIso f›
  refine PuncturedDiscData.isIso_of_map _ (fun p hp => ?_) fun q hq => ?_
  · obtain ⟨i, -, rfl⟩ := (Set.Finite.mem_toFinset _).1 hp
    exact (Set.Finite.mem_toFinset _).2 ⟨i, trivial, h i⟩
  · obtain ⟨i, hi, rfl⟩ := (Set.Finite.mem_toFinset _).1 hq
    exact ⟨x i, (Set.Finite.mem_toFinset _).2 ⟨i, hi, rfl⟩, (h i).symm⟩

variable {G : Over (Spec (CommRingCat.of k))} [GrpObj G] [IsProper X.hom]

/-- The disc of a node is that around a tuple that lists its labels. -/
instance isIso_tupleHom (A : ChainPoint.{u, w} X G) {N : ChainNode A.operation}
    {l : ι → FactorisationOperation.Label A.operation} {s : Set ι} (h : Set.range l = N.support)
    (hs : l '' s = N.punctured) : IsIso (A.tupleHom h hs) := by
  have : IsIso (A.tupleHom h hs).map := inferInstanceAs (IsIso (𝟙 A.algebra))
  have hid (p : testScheme A.algebra ⟶ X) : testHom (𝟙 A.algebra) ≫ p = p := by
    rw [PuncturedDiscData.testHom_id, Category.id_comp]
  refine PuncturedDiscData.isIso_of_map _ (fun p hp => ?_) fun q hq => ?_
  · obtain ⟨_, hj, rfl⟩ := (ChainNode.mem_pointsAt _).1 hp
    obtain ⟨i, rfl⟩ := h.ge hj
    exact (Set.Finite.mem_toFinset _).2 ⟨i, trivial, (hid _).symm⟩
  · obtain ⟨i, hi, rfl⟩ := (Set.Finite.mem_toFinset _).1 hq
    exact ⟨_, (ChainNode.mem_pointsAt _).2 ⟨l i, hs.le ⟨i, hi, rfl⟩, rfl⟩, hid _⟩

end LanglandsStatement
