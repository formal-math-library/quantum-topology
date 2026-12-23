import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.SchemePointsSheaf
import Mathlib.AlgebraicGeometry.Limits

/-!
# Affine schemes with a closed part doubled

Two copies of `Spec k` glued along an open `U` form a scheme over `Spec k` in which the complement
of `U` is doubled.  The copies are open sections, they cover, and over an algebra they give the
same point exactly when its spectrum maps into `U`.

## Main definitions and results

* `FurtherNotions.doubledScheme U`, with `FurtherNotions.firstCopy` and `FurtherNotions.secondCopy`.
* `FurtherNotions.sectionPoint i R`: the point over `R` given by a section `i`.
* `FurtherNotions.eq_sectionPoint_or`: over a local algebra these are the only points.
* `FurtherNotions.sectionPoint_copies_iff`
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedGeometry

noncomputable section

namespace FurtherNotions

variable {k : Type u} [CommRing k]

section Sections

variable {X : Over (Spec (CommRingCat.of k))} (i : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)

/-- The point over an algebra given by a section of a scheme over `Spec k`. -/
def sectionPoint (R : CommAlgCat.{u} k) : (largeSchemePoints X).obj R :=
  ⟨Over.mkIdTerminal.from _ ≫ i⟩

theorem map_sectionPoint ⦃R S : CommAlgCat.{u} k⦄ (f : R ⟶ S) :
    (largeSchemePoints X).map f (sectionPoint i R) = sectionPoint i S := by
  refine ULift.ext _ _ ?_
  show (algSpec _).map f.op ≫ Over.mkIdTerminal.from _ ≫ i = Over.mkIdTerminal.from _ ≫ i
  rw [← Category.assoc]
  exact congrArg (· ≫ i) (Over.mkIdTerminal.hom_ext _ _)

variable [IsOpenImmersion i.left]

/-- A point is the one of an open section exactly when it has its image there. -/
theorem eq_sectionPoint_iff {R : CommAlgCat.{u} k} (a : (largeSchemePoints X).obj R) :
    a = sectionPoint i R ↔ Set.range a.down.left ⊆ Set.range i.left := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · subst h
    rintro _ ⟨x, rfl⟩
    exact ⟨(Over.mkIdTerminal.from ((algSpec (CommRingCat.of k)).obj (op R))).left x, rfl⟩
  · let l : (algSpec (CommRingCat.of k)).obj (op R) ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))) :=
      Over.homMk (IsOpenImmersion.lift i.left a.down.left h) (by
        have := Over.w i
        rw [← this, ← Category.assoc, IsOpenImmersion.lift_fac]
        exact Over.w a.down)
    refine ULift.ext _ _ (Over.OverMorphism.ext ?_)
    refine (IsOpenImmersion.lift_fac i.left a.down.left h).symm.trans ?_
    exact congrArg (fun m ↦ CommaMorphism.left m ≫ i.left) (Over.mkIdTerminal.hom_ext l _)

/-- Being the point of an open section is an open condition. -/
theorem exists_opens_sectionPoint (R : CommAlgCat.{u} k) (a : (largeSchemePoints X).obj R) :
    ∃ W : TopologicalSpace.Opens (PrimeSpectrum R), ∀ (S : CommAlgCat.{u} k) (φ : R ⟶ S),
      (largeSchemePoints X).map φ a ∈ ({sectionPoint i S} : Set _) ↔
        Set.range (PrimeSpectrum.comap φ.hom.toRingHom) ⊆ (W : Set (PrimeSpectrum R)) := by
  refine ⟨a.down.left ⁻¹ᵁ i.left.opensRange, fun S φ ↦ (eq_sectionPoint_iff i _).trans ?_⟩
  have h : Set.range ((largeSchemePoints X).map φ a).down.left =
      a.down.left '' Set.range (PrimeSpectrum.comap φ.hom.toRingHom) :=
    Set.range_comp a.down.left (PrimeSpectrum.comap φ.hom.toRingHom)
  rw [h, Set.image_subset_iff]
  rfl

end Sections

variable (U : (Spec (CommRingCat.of k)).Opens)

/-- `Spec k` with the complement of the open `U` doubled: two copies of `Spec k` glued along `U`,
as a scheme over `Spec k`. -/
def doubledScheme : Over (Spec (CommRingCat.of k)) :=
  Over.mk (pushout.desc (𝟙 _) (𝟙 _) rfl : pushout U.ι U.ι ⟶ Spec (CommRingCat.of k))

/-- The first copy of `Spec k`. -/
def firstCopy : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ doubledScheme U :=
  Over.homMk (pushout.inl U.ι U.ι) (pushout.inl_desc _ _ _)

/-- The second copy of `Spec k`. -/
def secondCopy : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ doubledScheme U :=
  Over.homMk (pushout.inr U.ι U.ι) (pushout.inr_desc _ _ _)

instance : IsOpenImmersion (firstCopy U).left :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (span U.ι U.ι) WalkingSpan.left))

instance : IsOpenImmersion (secondCopy U).left :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (span U.ι U.ι) WalkingSpan.right))

/-- The two copies cover. -/
theorem mem_range_firstCopy_or (x : (doubledScheme U).left) :
    x ∈ Set.range (firstCopy U).left ∨ x ∈ Set.range (secondCopy U).left := by
  obtain ⟨i, y, hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (span U.ι U.ι) x
  match i with
  | .none =>
    refine Or.inl ⟨U.ι y, Eq.trans ?_ hy⟩
    exact congrArg (fun f : U.toScheme ⟶ _ ↦ f y)
      (colimit.w (span U.ι U.ι) WalkingSpan.Hom.fst)
  | .some .left => exact Or.inl ⟨y, hy⟩
  | .some .right => exact Or.inr ⟨y, hy⟩

/-- The two copies of a point are the same exactly when it lies in `U`. -/
theorem firstCopy_eq_secondCopy_iff (x : Spec (CommRingCat.of k)) :
    (firstCopy U).left x = (secondCopy U).left x ↔ x ∈ U := by
  refine (Scheme.IsLocallyDirected.ι_eq_ι_iff (span U.ι U.ι) (i := WalkingSpan.left)
    (j := WalkingSpan.right)).trans ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨i, a, b, y, hy, -⟩
    match i, a, b with
    | .none, a, b =>
      obtain rfl : a = WalkingSpan.Hom.fst := Subsingleton.elim _ _
      exact hy ▸ y.2
  · exact ⟨.none, WalkingSpan.Hom.fst, WalkingSpan.Hom.snd, ⟨x, hx⟩, rfl, rfl⟩

/-- **A point over a local algebra lies in one of the copies.** -/
theorem eq_sectionPoint_or {R : CommAlgCat.{u} k} [IsLocalRing R]
    (a : (largeSchemePoints (doubledScheme U)).obj R) :
    a = sectionPoint (firstCopy U) R ∨ a = sectionPoint (secondCopy U) R := by
  let f : Spec (CommRingCat.of R) ⟶ (doubledScheme U).left := a.down.left
  have key : ∀ V : (doubledScheme U).left.Opens, f (IsLocalRing.closedPoint R) ∈ V →
      ∀ x, f x ∈ V := fun V hV x ↦
    (show x ∈ f ⁻¹ᵁ V from (IsLocalRing.closedPoint_mem_iff (f ⁻¹ᵁ V)).1 hV ▸ trivial)
  refine (mem_range_firstCopy_or U (f (IsLocalRing.closedPoint R))).imp (fun h ↦ ?_) fun h ↦ ?_
  · exact (eq_sectionPoint_iff _ _).2 (Set.range_subset_iff.2
      (key (firstCopy U).left.opensRange h))
  · exact (eq_sectionPoint_iff _ _).2 (Set.range_subset_iff.2
      (key (secondCopy U).left.opensRange h))

/-- **The copies agree over an algebra exactly when its spectrum maps into `U`.** -/
theorem sectionPoint_copies_iff (R : CommAlgCat.{u} k) :
    sectionPoint (firstCopy U) R = sectionPoint (secondCopy U) R ↔
      ∀ x, PrimeSpectrum.comap (algebraMap k R) x ∈ U := by
  have hs : ∀ (i : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ doubledScheme U)
      (x : Spec (CommRingCat.of k)), (doubledScheme U).hom (i.left x) = x := fun i x ↦
    congrArg (fun m : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k) ↦ m x) (Over.w i)
  let t := Over.mkIdTerminal.from ((algSpec (CommRingCat.of k)).obj (op R))
  have ht : ∀ x, t.left x = PrimeSpectrum.comap (algebraMap k R) x := fun x ↦
    congrArg (fun m : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of k) ↦ m x)
      ((Category.comp_id _).symm.trans (Over.w t))
  refine (eq_sectionPoint_iff _ _).trans ⟨fun h x ↦ ?_, ?_⟩
  · obtain ⟨y, hy⟩ := h ⟨x, rfl⟩
    have hy' : (secondCopy U).left y = (firstCopy U).left (t.left x) := hy
    obtain rfl : y = t.left x :=
      (hs _ y).symm.trans ((congrArg _ hy').trans (hs (firstCopy U) _))
    exact (congrArg (· ∈ U) (ht x)).mp ((firstCopy_eq_secondCopy_iff U _).1 hy'.symm)
  · rintro h _ ⟨x, rfl⟩
    exact ⟨t.left x, ((firstCopy_eq_secondCopy_iff U _).2 ((ht x).symm ▸ h x)).symm⟩

end FurtherNotions

end
