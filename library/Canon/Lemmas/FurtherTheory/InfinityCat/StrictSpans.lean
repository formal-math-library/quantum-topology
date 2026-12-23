import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesCospans
import Canon.Lemmas.InfinityCat.ColimitSkeleta.Preservation

/-!
# Colimits of spans in a coherent nerve from strict squares

Moving the legs of a commutative square of a simplicial category along morphisms that the coherent
nerve inverts does not change its span up to natural equivalence.  So the spans of the nerve have
colimits, preserved by a map out of it, as soon as every span can be moved to that of a commutative
square which gives pushout squares in the nerve and in the target of the map.

See more: Lurie, *Higher topos theory*, Theorem 4.2.4.1 and Proposition 4.4.2.2.

## Main results

* `FurtherTheory.StrictSpans.hasPreservedColimit_of_isPushoutSquare`: the colimit of a span.
* `FurtherTheory.StrictSpans.areNaturallyEquivalent_squareSpan`: moving the legs.
* `FurtherTheory.StrictSpans.hasPreservedColimit_of_legs`: the criterion.
-/

universe v u

open CategoryTheory SSet Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite InfinityCat CoherentNerve Limits FoundationalLemmas.SigmaInfinity

noncomputable section

namespace FurtherTheory.StrictSpans

attribute [local instance 2000] Preorder.smallCategory

/-- A span has a colimit that `F` preserves if it is naturally equivalent to the span of a pushout
square that `F` carries to a pushout square. -/
theorem hasPreservedColimit_of_isPushoutSquare {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    {F : X ⟶ Y} {z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X}
    (hz : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (hF : IsPushoutSquare ((unitSquareTriangle 0 1).map (z ≫ F))
      ((unitSquareTriangle 1 0).map (z ≫ F)))
    {σ : pushout intervalZero.{u} intervalZero.{u} ⟶ X}
    (h : AreNaturallyEquivalent (squareSpan.ι ≫ z) (squareSpanIsoPushout.inv ≫ σ)) :
    HasPreservedColimit F σ := by
  let e := squareSpanIsoPushout.{u}
  rw [isPushoutSquare_iff_squareSpan] at hz hF
  obtain ⟨c, x, hc₀, hc, hG⟩ := hz.exists_of_areNaturallyEquivalent (p' := e.inv ≫ σ) (by
    rwa [ι₀_comp_assoc, ← Category.assoc ι₀, ι₀_squareCollapse, Category.id_comp])
  have hcF := hG Y F (by simpa only [Category.assoc, NatTrans.comp_app_apply] using hF)
  have h₀ : ι₀ ≫ e.hom ▷ Δ[1] ≫ c = σ := by
    rw [ι₀_comp_assoc, hc₀, e.hom_inv_id_assoc]
  have h₁ : ι₁ ≫ e.hom ▷ Δ[1] ≫ c = SSet.const x := by rw [ι₁_comp_assoc, hc.1, comp_const]
  refine ⟨altSlice.coconeVertexOf _ x h₀ h₁, (isColimitCocone_iff_isStronglyInitial_coconeVertexOf
    _ x h₀ h₁).1 ((isColimitCocone_whiskerRight_iff e c x hc.1).2 hc), ?_⟩
  rw [altSlice.postcomp_app_coconeVertexOf, ← isColimitCocone_iff_isStronglyInitial_coconeVertexOf,
    Category.assoc]
  exact (isColimitCocone_whiskerRight_iff e _ _ hcF.1).2 hcF

variable {C : Type u} [Category.{v} C]

section Transformations

variable {S S' : Fin 2 × Fin 2 ⥤ C}

/-- A transformation of squares as a cube. -/
def cube (τ : S ⟶ S') : Fin 2 × (Fin 2 × Fin 2) ⥤ C where
  obj c := ((ComposableArrows.mk₁ τ).obj c.1).obj c.2
  map {a b} h := ((ComposableArrows.mk₁ τ).obj a.1).map (homOfLE (leOfHom h).2) ≫
    ((ComposableArrows.mk₁ τ).map (homOfLE (leOfHom h).1)).app b.2
  map_id a := (congrArg₂ (· ≫ ·) (((ComposableArrows.mk₁ τ).obj a.1).map_id a.2)
    (congrArg (NatTrans.app · a.2) ((ComposableArrows.mk₁ τ).map_id a.1))).trans
      (Category.comp_id _)
  map_comp {a b c} h k := by
    rw [Category.assoc, ← Category.assoc (((ComposableArrows.mk₁ τ).map _).app b.2),
      ← NatTrans.naturality, Category.assoc,
      ← Category.assoc (((ComposableArrows.mk₁ τ).obj a.1).map _), ← Functor.map_comp,
      ← NatTrans.comp_app, ← Functor.map_comp]
    congr

variable [SimplicialCategory C]

/-- The cylinder between strict squares that a transformation of squares gives. -/
def cylinder (τ : S ⟶ S') :
    ((Δ[1] : SSet.{max u v}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ SimplicialNerve C where
  app d := ↾fun x => (ofNerve C).app d
    (((stdSimplex.asOrderHom x.2).prod (squareVertices x.1)).monotone.functor ⋙ cube τ)
  naturality d d' θ := by
    ext x
    exact NatTrans.naturality_apply (ofNerve C) θ
      (((stdSimplex.asOrderHom x.2).prod (squareVertices x.1)).monotone.functor ⋙ cube τ)

/-- The cylinder starts at the first square. -/
theorem ι₀_cylinder (τ : S ⟶ S') : ι₀ ≫ cylinder τ = strictSquare S := by
  ext d x
  refine congrArg ((ofNerve C).app d) (CategoryTheory.Functor.hext (fun i => rfl) fun i j f => ?_)
  exact heq_of_eq (Category.comp_id _)

/-- The cylinder ends at the second square. -/
theorem ι₁_cylinder (τ : S ⟶ S') : ι₁ ≫ cylinder τ = strictSquare S' := by
  ext d x
  refine congrArg ((ofNerve C).app d) (CategoryTheory.Functor.hext (fun i => rfl) fun i j f => ?_)
  exact heq_of_eq (Category.comp_id _)

/-- The component of the cylinder at a vertex is that of the transformation. -/
theorem component_cylinder (τ : S ⟶ S')
    (k : ((Δ[1] : SSet.{max u v}) ⊗ Δ[1] : SSet.{max u v}) _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ cylinder τ) =
      (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ (τ.app (squareVertices k 0))) := by
  rw [SSet.yonedaEquiv_comp]
  refine congrArg ((ofNerve C).app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact (congrArg (· ≫ _) ((S.map_id _))).trans (Category.id_comp _)

/-- Squares joined by a transformation that the coherent nerve inverts outside the last corner have
naturally equivalent spans. -/
theorem areNaturallyEquivalent_squareSpan (τ : S ⟶ S')
    (hτ : ∀ c : Fin 2 × Fin 2, c ≠ (1, 1) →
      InvertsEdge (ofNerve C) (ComposableArrows.mk₁ (τ.app c))) :
    AreNaturallyEquivalent (squareSpan.ι ≫ strictSquare S) (squareSpan.ι ≫ strictSquare S') := by
  refine ⟨squareSpan.ι ▷ Δ[1] ≫ cylinder τ, ?_, ?_, fun k => ?_⟩
  · rw [ι₀_comp_assoc, ι₀_cylinder]
  · rw [ι₁_comp_assoc, ι₁_cylinder]
  · have h : squareVertices (squareSpan.ι.app _ k) 0 ≠ ((1, 1) : Fin 2 × Fin 2) := fun e =>
      k.2.elim (fun h => absurd ((h 0).symm.trans (congrArg Prod.fst e)) (by decide))
        fun h => absurd ((h 0).symm.trans (congrArg Prod.snd e)) (by decide)
    rw [← Category.assoc, lift_whiskerRight, SSet.const_comp, component_cylinder]
    exact hτ _ h

end Transformations

section Legs

variable {A B A' B' : C} {top : A ⟶ B} {left : A ⟶ A'} {right : B ⟶ B'} {bot : A' ⟶ B'}
  {w : left ≫ bot = top ≫ right} {A₁ B₁ A'₁ B'₁ : C} {top₁ : A₁ ⟶ B₁} {left₁ : A₁ ⟶ A'₁}
  {right₁ : B₁ ⟶ B'₁} {bot₁ : A'₁ ⟶ B'₁} {w₁ : left₁ ≫ bot₁ = top₁ ≫ right₁}

/-- A transformation of commutative squares by its components at the corners. -/
def squareHom (a : A ⟶ A₁) (b : B ⟶ B₁) (a' : A' ⟶ A'₁) (b' : B' ⟶ B'₁)
    (ht : top ≫ b = a ≫ top₁) (hl : left ≫ a' = a ≫ left₁) (hr : right ≫ b' = b ≫ right₁)
    (hb : bot ≫ b' = a' ≫ bot₁) :
    squareOfMaps top left right bot w ⟶ squareOfMaps top₁ left₁ right₁ bot₁ w₁ :=
  let G : ComposableArrows (ComposableArrows C 1) 1 :=
    ComposableArrows.mk₁ (ComposableArrows.homMk₁ top bot w :
      ComposableArrows.mk₁ left ⟶ ComposableArrows.mk₁ right)
  let G₁ : ComposableArrows (ComposableArrows C 1) 1 :=
    ComposableArrows.mk₁ (ComposableArrows.homMk₁ top₁ bot₁ w₁ :
      ComposableArrows.mk₁ left₁ ⟶ ComposableArrows.mk₁ right₁)
  let T : G ⟶ G₁ := ComposableArrows.homMk₁ (ComposableArrows.homMk₁ a a' hl)
    (ComposableArrows.homMk₁ b b' hr) (ComposableArrows.hom_ext₁ ht hb)
  { app := fun c => (T.app c.1).app c.2
    naturality := fun c d h => by
      change ((G.obj c.1).map _ ≫ (G.map _).app d.2) ≫ (T.app d.1).app d.2 =
        (T.app c.1).app c.2 ≫ (G₁.obj c.1).map _ ≫ (G₁.map _).app d.2
      rw [Category.assoc, ← NatTrans.comp_app, T.naturality, NatTrans.comp_app, ← Category.assoc,
        ← Category.assoc, (T.app c.1).naturality] }

end Legs

variable [SimplicialCategory C]

/-- A span in the coherent nerve is that of two morphisms with one source. -/
theorem exists_legs (q : (squareSpan : SSet.{max u v}) ⟶ SimplicialNerve C) :
    ∃ (L N M : C) (g : L ⟶ N) (f : L ⟶ M), ∀ (Z : C) (r : N ⟶ Z) (b : M ⟶ Z)
      (w : f ≫ b = g ≫ r), squareSpan.ι ≫ strictSquare (squareOfMaps g f r b w) = q := by
  let e := squareSpanIsoHorn.{max u v}
  have key : ∀ σ : (SimplicialNerve C) _⦋1⦌, ∃ (P Y : C) (f : P ⟶ Y),
      σ = (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f) := fun σ =>
    ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ σ⟩
  obtain ⟨L, N, g, hg⟩ := key (SSet.yonedaEquiv (horn₂₀.ι₀₁ ≫ e.inv ≫ q))
  obtain ⟨L', M, f, hf⟩ := key (SSet.yonedaEquiv (horn₂₀.ι₀₂ ≫ e.inv ≫ q))
  obtain rfl : L = L' := by
    have h : (SimplicialNerve C).δ 1 (SSet.yonedaEquiv (horn₂₀.ι₀₁ ≫ e.inv ≫ q)) =
        (SimplicialNerve C).δ 1 (SSet.yonedaEquiv (horn₂₀.ι₀₂ ≫ e.inv ≫ q)) := by
      rw [δ_yonedaEquiv_eq_app, δ_yonedaEquiv_eq_app]
      exact congrArg ((e.inv ≫ q).app _) (Subtype.ext (SSet.stdSimplex.ext _ _ fun l => by
        fin_cases l; rfl))
    rw [hf, hg] at h
    exact congrArg (fun v : (SimplicialNerve C) _⦋0⦌ => v.obj ⟨⟨0⟩⟩) h
  refine ⟨L, N, M, g, f, fun Z r b w => ?_⟩
  refine (cancel_epi e.inv).1 (horn₂₀.isPushout.hom_ext ?_ ?_)
  · refine SSet.yonedaEquiv.injective (Eq.trans ?_ hg.symm)
    refine (yonedaEquiv_comp_strictSquare _ (horn₂₀.ι₀₁ ≫ e.inv ≫ squareSpan.ι)
      (by decide : ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0)) rfl rfl).trans ?_
    rw [squareOfMaps_top]
    rfl
  · refine SSet.yonedaEquiv.injective (Eq.trans ?_ hf.symm)
    refine (yonedaEquiv_comp_strictSquare _ (horn₂₀.ι₀₂ ≫ e.inv ≫ squareSpan.ι)
      (by decide : ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1)) rfl rfl).trans ?_
    rw [squareOfMaps_left]
    rfl

/-- The edge of an identity is invertible. -/
theorem invertsEdge_id (x : C) : InvertsEdge (ofNerve C) (ComposableArrows.mk₁ (𝟙 x)) := by
  refine isInvertibleEdge_of_edge_eq (f := SSet.Edge.id ((ofNerve C).app _ (nerveEquiv.symm x))) ?_
    (isInvertibleEdge_id _)
  exact (SSet.σ_naturality_apply (ofNerve C) (0 : Fin 1) (nerveEquiv.symm x)).symm.trans
    (congrArg _ (nerve.σ_zero_nerveEquiv_symm x))

/-- **Colimits of spans from strict squares.** In a simplicial category with a terminal object, let
every span be that of a commutative square which the coherent nerve and `F` turn into pushout
squares, up to moving the two legs along morphisms that the nerve inverts. Then every span of the
nerve has a colimit that `F` preserves. -/
theorem hasPreservedColimit_of_legs {Y : SSet.{max u v}} [Quasicategory (SimplicialNerve C)]
    [Quasicategory Y] {F : SimplicialNerve C ⟶ Y} {Z : C} (hZ : IsTerminal Z)
    (H : ∀ {L N M : C} (g : L ⟶ N) (f : L ⟶ M), ∃ (K K' D : C) (i : L ⟶ K) (i' : L ⟶ K')
      (p : K ⟶ D) (p' : K' ⟶ D) (w : i' ≫ p' = i ≫ p) (r : K ⟶ N) (r' : K' ⟶ M),
      i ≫ r = g ∧ i' ≫ r' = f ∧ InvertsEdge (ofNerve C) (ComposableArrows.mk₁ r) ∧
        InvertsEdge (ofNerve C) (ComposableArrows.mk₁ r') ∧
        IsPushoutSquare ((unitSquareTriangle 0 1).map (strictSquare (squareOfMaps i i' p p' w)))
          ((unitSquareTriangle 1 0).map (strictSquare (squareOfMaps i i' p p' w))) ∧
        IsPushoutSquare
          ((unitSquareTriangle 0 1).map (strictSquare (squareOfMaps i i' p p' w) ≫ F))
          ((unitSquareTriangle 1 0).map (strictSquare (squareOfMaps i i' p p' w) ≫ F)))
    (σ : pushout intervalZero.{max u v} intervalZero.{max u v} ⟶ SimplicialNerve C) :
    HasPreservedColimit F σ := by
  obtain ⟨L, N, M, g, f, hq⟩ := exists_legs (squareSpanIsoPushout.inv ≫ σ)
  obtain ⟨K, K', D, i, i', p, p', w, r, r', hg, hf, hr, hr', hz, hF⟩ := H g f
  refine hasPreservedColimit_of_isPushoutSquare hz hF ?_
  rw [← hq Z (hZ.from N) (hZ.from M) (hZ.hom_ext _ _)]
  refine areNaturallyEquivalent_squareSpan (squareHom (𝟙 L) r r' (hZ.from D)
    (hg.trans (Category.id_comp g).symm) (hf.trans (Category.id_comp f).symm) (hZ.hom_ext _ _)
    (hZ.hom_ext _ _)) fun c hc => ?_
  obtain rfl | rfl | rfl | rfl : c = (0, 0) ∨ c = (1, 0) ∨ c = (0, 1) ∨ c = (1, 1) := by
    revert c; decide
  · exact invertsEdge_id L
  · exact hr
  · exact hr'
  · exact absurd rfl hc

end FurtherTheory.StrictSpans
