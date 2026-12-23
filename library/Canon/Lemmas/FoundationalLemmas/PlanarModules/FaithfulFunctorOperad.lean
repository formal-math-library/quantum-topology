import Canon.AlgebraicTopology.Quasicategory.Operad.NonSymmetric.Generalized
import Canon.Lemmas.InfinityCat.NerveFibration
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.KanExtension.ColimitCriterion
import Canon.Lemmas.SSet.NerveCocartesianEdge
import Canon.Lemmas.SSet.NerveCocartesianLift

/-!
# Faithful functors to `Δᵒᵖ` as generalized non-symmetric ∞-operads

For a faithful functor `π : D ⥤ Δᵒᵖ` of small categories, the map of nerves of `π` is a
generalized non-symmetric ∞-operad as soon as inert maps have coCartesian lifts, every diagram
of coCartesian morphisms over `G_{[n]/}` extends to a coCartesian cone, and the legs of such a
cone detect which maps of `Δᵒᵖ` lift to morphisms into its point.

## Main results

* `FoundationalLemmas.PlanarModules.isGeneralizedNonSymmetricOperad_liftedNerveMap`.
-/

open CategoryTheory Limits Simplicial Opposite SimplexCategory

noncomputable section

namespace FoundationalLemmas.PlanarModules

/-! ### Functors and maps of lifted nerves -/

section Nerves

variable {K D : Type} [SmallCategory K] [SmallCategory D]

/-- The nerve of a small category, lifted to the lowest universe. -/
abbrev liftedNerve (K : Type) [SmallCategory K] : SSet.{0} := SSet.uliftFunctor.{0}.obj (nerve K)

/-- The map of lifted nerves of a functor. -/
abbrev liftedNerveMap (F : K ⥤ D) : liftedNerve K ⟶ liftedNerve D :=
  SSet.uliftFunctor.{0}.map (nerveMap F)

/-- The vertex of the lifted nerve at an object. -/
abbrev vertex (x : K) : (liftedNerve K) _⦋0⦌ := ULift.up (ComposableArrows.mk₀ x)

/-- The edge of the lifted nerve at a morphism. -/
abbrev edge {x y : K} (f : x ⟶ y) : (liftedNerve K) _⦋1⦌ := ULift.up (ComposableArrows.mk₁ f)

/-- A functor sends the edge of a morphism to the edge of its image. -/
theorem liftedNerveMap_app_edge (F : K ⥤ D) {x y : K} (f : x ⟶ y) :
    (liftedNerveMap F).app _ (edge f) = edge (F.map f) :=
  ULift.ext _ _ (nerveMap_app_mk₁ F f)

/-- Every edge of a lifted nerve is the edge of a morphism. -/
theorem exists_eq_edge (e : (liftedNerve K) _⦋1⦌) : ∃ (x y : K) (f : x ⟶ y), e = edge f := by
  obtain ⟨x, y, f, h⟩ := ComposableArrows.mk₁_surjective e.down
  exact ⟨x, y, f, ULift.ext _ _ h⟩

/-- Every map between lifted nerves comes from a functor. -/
theorem exists_functor (φ : liftedNerve K ⟶ liftedNerve D) :
    ∃ F : K ⥤ D, φ = liftedNerveMap F := by
  refine ⟨InfinityCat.functorOfNerveMap
    (SSet.uliftUp (nerve K) ≫ φ ≫ SSet.uliftDown (nerve D)), ?_⟩
  rw [liftedNerveMap, InfinityCat.nerveMap_functorOfNerveMap]
  rfl

/-- A functor is determined by its map of lifted nerves. -/
theorem functor_eq_of_liftedNerveMap_eq {F G : K ⥤ D} (h : liftedNerveMap F = liftedNerveMap G) :
    F = G :=
  InfinityCat.NerveCone.nerveMap_injective
    (congrArg (fun φ => SSet.uliftUp (nerve K) ≫ φ ≫ SSet.uliftDown (nerve D)) h)

/-- Two maps to the lifted nerve of a category are equal when they agree on vertices and after a
faithful functor. -/
theorem hom_ext_of_faithful {E : Type} [SmallCategory E] (π : D ⥤ E) [π.Faithful] {X : SSet.{0}}
    {f g : X ⟶ liftedNerve D} (h : f ≫ liftedNerveMap π = g ≫ liftedNerveMap π)
    (h₀ : ∀ v : X _⦋0⦌, f.app _ v = g.app _ v) : f = g := by
  ext k x
  apply ULift.ext
  have hobj : ∀ i : Fin (k.unop.len + 1), (f.app k x).down.obj i = (g.app k x).down.obj i := by
    intro i
    have := h₀ (X.map (SimplexCategory.const ⦋0⦌ k.unop i).op x)
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply] at this
    exact congrArg (fun z : (liftedNerve D) _⦋0⦌ => z.down.obj 0) this
  refine CategoryTheory.Functor.ext hobj fun i j a => π.map_injective ?_
  have e := Functor.congr_hom (congrArg (fun φ : X ⟶ liftedNerve E => (φ.app k x).down) h) a
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact e

/-- The map of lifted nerves of a functor is an inner fibration. -/
theorem innerFibrations_liftedNerveMap (F : K ⥤ D) : SSet.innerFibrations (liftedNerveMap F) := by
  let u : ∀ X : SSet.{0}, X ≅ SSet.uliftFunctor.{0}.obj X := fun X =>
    ⟨SSet.uliftUp X, SSet.uliftDown X, rfl, rfl⟩
  exact ((SSet.innerFibrations).arrow_mk_iso_iff
    (Arrow.isoMk (u (nerve K)) (u (nerve D)) rfl : Arrow.mk (nerveMap F) ≅
      Arrow.mk (liftedNerveMap F))).1
        (InfinityCat.innerFibration_nerveMap F).1

end Nerves

/-! ### The criterion -/

variable {D : Type} [SmallCategory D] (π : D ⥤ SimplexCategoryᵒᵖ)

/-- Inert maps of `Δᵒᵖ` have coCartesian lifts at every object over their source. -/
def HasInertLifts : Prop :=
  ∀ (x : D) {b : SimplexCategoryᵒᵖ} (w : π.obj x ⟶ b), SSet.IsInertDeltaOpEdge (edge w) →
    ∃ (y : D) (hy : π.obj y = b) (f : x ⟶ y), π.map f = w ≫ eqToHom hy.symm ∧
      SSet.IsCocartesianEdge (liftedNerveMap π) (edge f)

/-- A diagram of coCartesian morphisms over `G_{[n]/}` extends to a cone over `p_{[n]}` all of
whose morphisms are coCartesian. -/
def ExtendsToCones : Prop :=
  ∀ (n : ℕ) (d : ElementaryUnder n ⥤ D), d ⋙ π = WithInitial.incl ⋙ elementaryCone n →
    (∀ ⦃k k' : ElementaryUnder n⦄ (f : k ⟶ k'),
      SSet.IsCocartesianEdge (liftedNerveMap π) (edge (d.map f))) →
    ∃ C : WithInitial (ElementaryUnder n) ⥤ D, C ⋙ π = elementaryCone n ∧
      (∀ k, C.obj (WithInitial.of k) = d.obj k) ∧
      ∀ ⦃a b : WithInitial (ElementaryUnder n)⦄ (f : a ⟶ b),
        SSet.IsCocartesianEdge (liftedNerveMap π) (edge (C.map f))

/-- A map of `Δᵒᵖ` into the point of a coCartesian cone over `p_{[n]}` lifts to a morphism as
soon as its composites with all legs do. -/
def DetectsLiftsByLegs : Prop :=
  ∀ (n : ℕ) (C : WithInitial (ElementaryUnder n) ⥤ D), C ⋙ π = elementaryCone n →
    (∀ ⦃a b : WithInitial (ElementaryUnder n)⦄ (f : a ⟶ b),
      SSet.IsCocartesianEdge (liftedNerveMap π) (edge (C.map f))) →
    ∀ (x : D) (w : π.obj x ⟶ π.obj (C.obj WithInitial.star)),
      (∀ k, ∃ g : x ⟶ C.obj (WithInitial.incl.obj k),
        π.map g = w ≫ π.map (C.map (WithInitial.homTo k))) →
      ∃ g : x ⟶ C.obj WithInitial.star, π.map g = w

variable {π} [π.Faithful]

/-- A faithful functor to `Δᵒᵖ` with inert lifts, cones and detection by legs gives a generalized
non-symmetric ∞-operad. -/
theorem isGeneralizedNonSymmetricOperad_liftedNerveMap (hL : HasInertLifts π)
    (hE : ExtendsToCones π) (hR : DetectsLiftsByLegs π) :
    SSet.IsGeneralizedNonSymmetricOperad (liftedNerveMap π) := by
  refine ⟨innerFibrations_liftedNerveMap _, ?_, ?_, ?_⟩
  · intro x g hg hx
    obtain ⟨b, b', w, rfl⟩ := exists_eq_edge g
    obtain ⟨c, hc⟩ := ComposableArrows.mk₀_surjective x.down
    obtain rfl : x = vertex c := ULift.ext _ _ hc
    obtain rfl : b = π.obj c := congrArg (fun z : SSet.deltaOpNerve.{0} _⦋0⦌ => z.down.obj 0) hx
    obtain ⟨y, rfl, f, hf, hcart⟩ := hL c w hg
    rw [eqToHom_refl, Category.comp_id] at hf
    refine ⟨edge f, ULift.ext _ _ (ComposableArrows.ext₀ rfl), ?_, hcart⟩
    rw [liftedNerveMap_app_edge, hf]
  · intro n d hd hdc
    obtain ⟨d, rfl⟩ := exists_functor d
    obtain ⟨C, hC, hobj, hcart⟩ := hE n d (functor_eq_of_liftedNerveMap_eq hd)
      fun k k' f => liftedNerveMap_app_edge d f ▸ hdc (edge f)
    refine ⟨liftedNerveMap C, hom_ext_of_faithful π (Eq.trans ?_ hd.symm) (fun v => ?_),
      congrArg liftedNerveMap hC, fun e => ?_⟩
    · exact congrArg (fun F => liftedNerveMap (WithInitial.incl ⋙ F)) hC
    · obtain ⟨k, hk⟩ := ComposableArrows.mk₀_surjective v.down
      obtain rfl : v = vertex k := ULift.ext _ _ hk
      exact ULift.ext _ _ (ComposableArrows.ext₀ (hobj k))
    · obtain ⟨a, b, f, rfl⟩ := exists_eq_edge e
      rw [liftedNerveMap_app_edge]
      exact hcart f
  · intro n c hc hcc m σ τ hσc hσ
    obtain ⟨G, rfl⟩ := exists_functor τ
    obtain ⟨C, rfl⟩ := exists_functor c
    have hC : C ⋙ π = elementaryCone n := functor_eq_of_liftedNerveMap_eq hc
    let Z := Join (Fin (m + 2)) (ElementaryUnder n)
    let B : (liftedNerve Z).Subcomplex := SSet.joinBoundary m (ElementaryUnder n)
    have hvtx : ∀ w : Z, vertex w ∈ B.obj (op ⦋0⦌) := by
      intro w
      by_cases h0 : w = Join.left 0
      · refine ⟨1, fun i => ?_⟩
        change w ≠ _
        rw [h0]
        exact fun h1 => absurd (Join.left.inj h1) (by simp)
      · exact ⟨0, fun i => h0⟩
    let ob : Z → D := fun w => (σ.app _ ⟨_, hvtx w⟩).down.obj 0
    have hb : ∀ w, π.obj (ob w) = G.obj w := fun w => by
      have := congrArg (fun φ : (B : SSet.{0}) ⟶ SSet.deltaOpNerve.{0} =>
        (φ.app _ ⟨_, hvtx w⟩).down.obj 0) hσ
      exact this.symm
    have hedge : ∀ {a b : Z} (f : a ⟶ b) (hf : edge f ∈ B.obj (op ⦋1⦌)),
        ∃ e : ob a ⟶ ob b, π.map e = eqToHom (hb a) ≫ G.map f ≫ eqToHom (hb b).symm ∧
          σ.app _ ⟨_, hf⟩ = edge e := by
      intro a b f hf
      obtain ⟨x, y, e, he⟩ := exists_eq_edge (σ.app _ ⟨_, hf⟩)
      have h1 : ∀ i : Fin 2, ((σ.app _ ⟨_, hf⟩).down.obj i) =
          ob ((ComposableArrows.mk₁ f).obj i) := by
        intro i
        have h2 := NatTrans.naturality_apply σ (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op
          (⟨_, hf⟩ : (B : SSet.{0}) _⦋1⦌)
        have h3 : (B : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op
            (⟨_, hf⟩ : (B : SSet.{0}) _⦋1⦌) =
              ⟨_, hvtx ((ComposableArrows.mk₁ f).obj i)⟩ :=
          Subtype.ext (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
        rw [h3] at h2
        exact (congrArg (fun z : (liftedNerve D) _⦋0⦌ => z.down.obj 0) h2).symm
      rw [he] at h1
      obtain rfl : x = ob a := h1 0
      obtain rfl : y = ob b := h1 1
      refine ⟨e, ?_, he⟩
      have h4 := congrArg (fun φ : (B : SSet.{0}) ⟶ SSet.deltaOpNerve.{0} =>
        (φ.app _ ⟨_, hf⟩).down) hσ
      have h5 : (edge f).down ⋙ G = ComposableArrows.mk₁ e ⋙ π :=
        h4.trans (congrArg (fun z : (liftedNerve D) _⦋1⦌ => z.down ⋙ π) he)
      exact Functor.congr_hom h5.symm (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1)
    have hsource : ∀ (i : Fin (m + 2)) (k : ElementaryUnder n),
        edge (Join.edge i k : (Join.left i : Z) ⟶ Join.right k) ∈ B.obj (op ⦋1⦌) := by
      intro i k
      by_cases h0 : i = 0
      · refine ⟨1, fun l => ?_⟩
        subst h0
        fin_cases l
        · exact fun h1 => absurd (Join.left.inj h1) (by simp)
        · simp
      · refine ⟨0, fun l => ?_⟩
        fin_cases l
        · exact fun h1 => h0 (Join.left.inj h1)
        · simp
    have hlast : ob (Join.left (Fin.last (m + 1))) = C.obj WithInitial.star :=
      congrArg (fun z : (liftedNerve D) _⦋0⦌ => z.down.obj 0)
        (hσc 0 (vertex WithInitial.star) ⟨_, hvtx _⟩
          (ULift.ext _ _ (ComposableArrows.ext₀ rfl)))
    have hright : ∀ k, ob (Join.right k) = C.obj (WithInitial.incl.obj k) := fun k =>
      congrArg (fun z : (liftedNerve D) _⦋0⦌ => z.down.obj 0)
        (hσc 0 (vertex (WithInitial.of k)) ⟨_, hvtx _⟩
          (ULift.ext _ _ (ComposableArrows.ext₀ rfl)))
    have hexists : ∀ {a b : Z} (f : a ⟶ b), ∃ g : ob a ⟶ ob b,
        π.map g = eqToHom (hb a) ≫ G.map f ≫ eqToHom (hb b).symm := by
      intro a b f
      by_cases hf : edge f ∈ B.obj (op ⦋1⦌)
      · obtain ⟨e, he, -⟩ := hedge f hf
        exact ⟨e, he⟩
      · have hall : ∀ j : Fin (m + 2), a = Join.left j ∨ b = Join.left j := by
          intro j
          by_contra hj
          rw [not_or] at hj
          exact hf ⟨j, fun i => by fin_cases i <;> [exact hj.1; exact hj.2]⟩
        obtain rfl : b = Join.left (Fin.last (m + 1)) := by
          rcases hall (Fin.last (m + 1)) with rfl | h
          · rcases hall 0 with h0 | rfl
            · exact absurd (Join.left.inj h0) (by simp [Fin.ext_iff])
            · exact absurd (leOfHom (show Fin.last (m + 1) ⟶ (0 : Fin (m + 2)) from f.down))
                (by simp)
          · exact h
        cases a with
        | right j => exact f.elim
        | left i =>
          obtain ⟨g, hg⟩ := hR n C hC (fun a b f => liftedNerveMap_app_edge C f ▸ hcc (edge f))
            (ob (Join.left i))
            (eqToHom (hb _) ≫ G.map f ≫ eqToHom ((hb _).symm.trans (congrArg π.obj hlast)))
            fun k => by
              obtain ⟨e₀, he₀, -⟩ := hedge (Join.edge i k) (hsource i k)
              obtain ⟨e₁, he₁, hσ₁⟩ :=
                hedge (Join.edge (Fin.last (m + 1)) k) (hsource _ k)
              refine ⟨e₀ ≫ eqToHom (hright k), ?_⟩
              have h8 : edge e₁ = edge (C.map (WithInitial.homTo k)) := by
                rw [← hσ₁, ← liftedNerveMap_app_edge C]
                exact hσc 1 (edge (WithInitial.homTo k)) ⟨_, hsource _ k⟩
                  (ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim
                    (α := (Join.left (Fin.last (m + 1)) : Z) ⟶ Join.right k) _ _)))
              have h9 : C.map (WithInitial.homTo k) =
                  eqToHom hlast.symm ≫ e₁ ≫ eqToHom (hright k) :=
                Functor.congr_hom (congrArg ULift.down h8).symm
                  (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1)
              rw [h9, π.map_comp, π.map_comp, π.map_comp, he₀, he₁, eqToHom_map, eqToHom_map,
                Subsingleton.elim (α := (Join.left i : Z) ⟶ Join.right k) (Join.edge i k)
                  (f ≫ Join.edge (Fin.last (m + 1)) k), G.map_comp]
              simp
          refine ⟨g ≫ eqToHom hlast.symm, ?_⟩
          rw [π.map_comp, hg, eqToHom_map]
          simp
    let W : Z ⥤ D :=
      { obj := ob
        map := fun f => (hexists f).choose
        map_id := fun a => π.map_injective (by
          rw [(hexists (𝟙 a)).choose_spec]
          simp)
        map_comp := fun f g => π.map_injective (by
          rw [π.map_comp, (hexists (f ≫ g)).choose_spec, (hexists f).choose_spec,
            (hexists g).choose_spec]
          simp) }
    have hW : W ⋙ π = G :=
      CategoryTheory.Functor.ext hb fun a b f => (hexists f).choose_spec
    refine ⟨liftedNerveMap W, hom_ext_of_faithful π (Eq.trans ?_ hσ) (fun v => ?_),
      congrArg liftedNerveMap hW⟩
    · exact congrArg (fun F => B.ι ≫ liftedNerveMap F) hW
    · obtain ⟨w, hw⟩ := ComposableArrows.mk₀_surjective v.1.down
      obtain rfl : v = ⟨vertex w, hvtx w⟩ := Subtype.ext (ULift.ext _ _ hw)
      exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)

end FoundationalLemmas.PlanarModules
