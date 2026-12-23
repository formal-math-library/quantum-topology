import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.DegreeMaps

/-!
# Maps of complexes and the fixed elements of the stalks

On an open substack `V` let the cohomology sheaves of two complexes be uniform. A map between them
is zero in the cohomology on `V`, if it kills the elements of the stalks at the points of `V` that
the transition maps of the projective systems fix.

## Main results

* `FurtherNotions.WebsterWilliamson.largeHomology_map_eq_zero`
-/

open CategoryTheory DerivedCategory Limits Pretriangulated WebsterWilliamson QuotientStack
open StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section

variable {A B K H : Type*} [Category* A] [Category* B] [CommRing K] [Monoid H] {a : H}

/-- Let functors to representations detect the maps from `V` to `W` on the fixed elements. Then they
detect the value of a functor at a map, if it is a map between direct summands of `V` and `W`. -/
theorem map_eq_zero_of_forall_rep [HasZeroMorphisms B] {ι : Type*} {T : A ⥤ B}
    (G : ι → B ⥤ Rep.{1} K H) {Q : ι → A ⥤ Rep.{1} K H} (hQ : ∀ i, Q i = T ⋙ G i) {V W : B}
    (h : ∀ g : V ⟶ W, (∀ i (v : (G i).obj V), ((G i).obj V).ρ a v = v → ((G i).map g).hom v = 0) →
      g = 0) {X Y : A} (r : Retract (T.obj X) V) (s : Retract (T.obj Y) W) {f : X ⟶ Y}
    (hf : ∀ i (v : (Q i).obj X), ((Q i).obj X).ρ a v = v → ((Q i).map f).hom v = 0) :
    T.map f = 0 := by
  obtain rfl : Q = fun i ↦ T ⋙ G i := funext hQ
  have h₁ : T.map f = r.i ≫ (r.r ≫ T.map f ≫ s.i) ≫ s.r := by simp
  rw [h₁, h (r.r ≫ T.map f ≫ s.i) fun i v hv ↦ ?_, zero_comp, comp_zero]
  have h₂ := hf i (((G i).map r.r).hom v)
    ((Rep.hom_comm_apply ((G i).map r.r) a v).symm.trans (congrArg _ hv))
  rw [Functor.map_comp, Functor.map_comp]
  exact (congrArg ((G i).map s.i).hom h₂).trans (map_zero _)

/-- A functor that does not change the values of `T` does not change which fixed elements a map
kills. -/
theorem map_eq_zero_of_comp_iso {G : A ⥤ A} {T : A ⥤ Rep.{1} K H} (e : G ⋙ T ≅ T) {X Y : A}
    {g : X ⟶ Y} (h : ∀ v : T.obj X, (T.obj X).ρ a v = v → (T.map g).hom v = 0) (v : T.obj (G.obj X))
    (hv : (T.obj (G.obj X)).ρ a v = v) : (T.map (G.map g)).hom v = 0 := by
  have h₁ := h ((e.hom.app X).hom v)
    ((Rep.hom_comm_apply (e.hom.app X) a v).symm.trans (congrArg _ hv))
  have h₂ : (e.hom.app Y).hom ((T.map (G.map g)).hom v) = 0 :=
    (congr(($(e.hom.naturality g)).hom v)).trans h₁
  exact (congr(($(e.hom_inv_id_app Y)).hom _)).symm.trans
    ((congrArg (e.inv.app Y).hom h₂).trans (map_zero _))

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

/-- The restriction of a map to an open substack `V`, on the elements of the stalks that the
transition maps fix. -/
theorem largeCohomology_map_largeOpen_eq_zero {V : OpenPart S} {j : ℤ} {X Y : LargeComplex S F E}
    {g : X ⟶ Y} {P : GeometricPoint S F} {n : ℕ} (hn : n ≠ 0)
    (f : frobeniusPoint^[n] P.toPoint ≅ P.toPoint)
    (hg : P.point ∈ V.1 F → ∀ v : (largeCohomology f j).obj X,
      ((largeCohomology f j).obj X).ρ (1, .ofAdd 1) v = v → ((largeCohomology f j).map g).hom v = 0)
    (v : (largeCohomology f j).obj ((largeOpen E V).obj X))
    (hv : ((largeCohomology f j).obj ((largeOpen E V).obj X)).ρ (1, .ofAdd 1) v = v) :
    ((largeCohomology f j).map ((largeOpen E V).map g)).hom v = 0 := by
  by_cases hP : P.point ∈ V.1 F
  · exact map_eq_zero_of_comp_iso (largeOpenStalkIso E f hP j) (hg hP) v hv
  · rw [isZeroAt_largeOpen E (X := X) (fun h ↦ absurd h hP) n f hn j v hv]
    exact map_zero _

variable [FiniteDimensional ℚ_[ℓ] E] {T : Type} [CommRing T] [Algebra k T]
  [Algebra.FiniteType k T] {x : S.Points T}

/-- A map of complexes vanishes in the cohomology of degree `j` on an open substack `V`, if it kills
the elements of the stalks at the points of `V` that the transition maps fix, and the cohomology
sheaves are uniform on `V`. -/
theorem largeHomology_map_eq_zero (hx : IsAtlas x) {V : OpenPart S} {j : ℤ}
    {L M : Plus (WeilSystem S F (IntegerRing E))}
    (hL : uniformSystem S F _ ((Plus.homologyFunctor _ j).obj L))
    (hL' : ∀ P : GeometricPoint S F, IsNearlyAdic (ℓ : IntegerRing E)
      ((stalkSystem P.toPoint).obj ((Plus.homologyFunctor _ j).obj L)))
    (hM : uniformSystem S F _ ((extendedPart F _ V).obj ((Plus.homologyFunctor _ j).obj M)))
    {X Y : LargeComplex S F E}
    (r : Retract X ((ScalarExtension.of _ _ _ ⋙ Idempotents.toKaroubi _).obj L))
    (s : Retract Y ((ScalarExtension.of _ _ _ ⋙ Idempotents.toKaroubi _).obj M)) {g : X ⟶ Y}
    (hg : ∀ P : GeometricPoint S F, P.point ∈ V.1 F → ∀ (n : ℕ)
      (f : frobeniusPoint^[n] P.toPoint ≅ P.toPoint), n ≠ 0 → ∀ v : (largeCohomology f j).obj X,
        ((largeCohomology f j).obj X).ρ (1, .ofAdd 1) v = v →
          ((largeCohomology f j).map g).hom v = 0) :
    (largeHomology E j).map ((largeOpen E V).map g) = 0 := by
  obtain ⟨r'⟩ := nonempty_retract_of_iso (B := LargeComplex S F E) (D := LargeComplex S F E)
    (largeOpenIso F E V) r
  obtain ⟨s'⟩ := nonempty_retract_of_iso (B := LargeComplex S F E) (D := LargeComplex S F E)
    (largeOpenIso F E V) s
  obtain ⟨r''⟩ := nonempty_retract_of_iso (B := LargeComplex S F E) (D := LargeSheaf S F E)
    (largeHomologyIso S F E j) r'
  obtain ⟨s''⟩ := nonempty_retract_of_iso (B := LargeComplex S F E) (D := LargeSheaf S F E)
    (largeHomologyIso S F E j) s'
  refine map_eq_zero_of_forall_rep (T := largeHomology E j) (a := (1, .ofAdd 1))
    (ι := { i : Σ (P : GeometricPoint S F) (n : ℕ), frobeniusPoint^[n] P.toPoint ≅ P.toPoint //
      i.2.1 ≠ 0 }) (fun i ↦ largeStalk E i.1.2.2) (Q := fun i ↦ largeCohomology i.1.2.2 j)
      (fun _ ↦ rfl) (fun g hg ↦ eq_zero_of_largeStalk hx ?_
        (fun P ↦ isNearlyAdic_extendedPart V (hL' P)) ?_ g fun P n f hn ↦ hg ⟨⟨P, n, f⟩, hn⟩)
          r'' s'' fun i ↦ largeCohomology_map_largeOpen_eq_zero i.2 i.1.2.2 fun hP ↦ hg _ hP _ _ i.2
  · exact ObjectProperty.prop_of_iso _ ((homologyExtendedIso F _ V j).app L).symm
      (uniformSystem_leftAdjoint V hL)
  · exact ObjectProperty.prop_of_iso _ ((homologyExtendedIso F _ V j).app M).symm hM

end FurtherNotions.WebsterWilliamson
