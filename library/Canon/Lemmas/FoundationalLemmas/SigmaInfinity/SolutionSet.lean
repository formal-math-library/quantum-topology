import Canon.InfinityFoundations.Spectra
import Canon.Lemmas.InfinityCat.CoherentVertices
import Canon.Lemmas.InfinityCat.SolutionSet.UnderObjectsEdge
import Canon.Lemmas.InfinityCat.Stable.ArrowFillersLift
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.SpectraDiagrams
import Canon.Lemmas.InfinityCat.Subdiagram.Transformations

/-!
# Solution sets for `Ω^∞`

Let spectrum diagrams of spaces have small subdiagrams around small families of simplices.  An
edge from a space `c` to the value of `Ω^∞` at a spectrum factors strictly through the
subdiagram around the image of its map, so the objects under `c` of `Ω^∞` have a small weakly
initial set.

## Main results

* `FoundationalLemmas.SigmaInfinity.cylinder_app_degenerate`: the components of the homotopy from
  a subdiagram to the diagram are the maps of the family.
* `FoundationalLemmas.SigmaInfinity.exists_solutionSet_omegaInfinity`: the small set.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat CoherentNerve

noncomputable section

namespace FoundationalLemmas.SigmaInfinity

open CoherentNerve.Subdiagram (objAt vert valueAt arrowValue)
open InfinityFoundations (omegaInfinity spectra spectrumDiagrams staircaseToBand staircaseVertex)

section edges

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  {x y z : (SimplicialNerve C) _⦋0⦌}

/-- The edge of a map between the values of two vertices. -/
def edgeOfHom (f : x.obj ⟨⟨0⟩⟩ ⟶ y.obj ⟨⟨0⟩⟩) : Edge x y :=
  Edge.mk ((ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f))
    (((SSet.δ_naturality_apply (ofNerve C) (n := 0) 1 _).symm.trans
      (congrArg _ (show _ = nerveEquiv.symm (x.obj ⟨⟨0⟩⟩) from ComposableArrows.ext₀ rfl))).trans
        (eq_vertexOf_obj x).symm)
    (((SSet.δ_naturality_apply (ofNerve C) (n := 0) 0 _).symm.trans
      (congrArg _ (show _ = nerveEquiv.symm (y.obj ⟨⟨0⟩⟩) from ComposableArrows.ext₀ rfl))).trans
        (eq_vertexOf_obj y).symm)

/-- Every edge is the edge of a map. -/
theorem exists_edge_eq (e : Edge x y) :
    ∃ f : x.obj ⟨⟨0⟩⟩ ⟶ y.obj ⟨⟨0⟩⟩,
      e.edge = (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f) := by
  obtain ⟨s, hx, hy⟩ := e
  subst hx hy
  exact ⟨(underlying s).map (edgePath (⟨0⟩ : ULift.{v} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))),
    eq_ofOrderFunctor_mk₁ s⟩

/-- Edges of maps compose as the maps do. -/
theorem homMk_comp_of_edge_eq {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {e : Edge x y} {e' : Edge y z}
    {e'' : Edge x z} (he : e.edge = (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f))
    (he' : e'.edge = (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ g))
    (he'' : e''.edge = (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ (f ≫ g))) :
    SSet.Truncated.HomotopyCategory.homMk e.toTruncated ≫
        SSet.Truncated.HomotopyCategory.homMk e'.toTruncated =
      SSet.Truncated.HomotopyCategory.homMk e''.toTruncated := by
  have h : ∀ (i : Fin 3) {A B : C} (k : A ⟶ B),
      (nerve C).δ i (ComposableArrows.mk₂ f g) = ComposableArrows.mk₁ k →
        (SimplicialNerve C).δ i ((ofNerve C).app (op ⦋2⦌) (ComposableArrows.mk₂ f g)) =
          (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ k) := fun i _ _ k hk =>
    (SSet.δ_naturality_apply (ofNerve C) (n := 1) i _).symm.trans (congrArg _ hk)
  refine SSet.Truncated.HomotopyCategory.homMk_comp_homMk
    (SSet.Edge.CompStruct.mk ((ofNerve C).app (op ⦋2⦌) (ComposableArrows.mk₂ f g))
      ((h 2 f ?_).trans he.symm) ((h 0 g ?_).trans he'.symm)
      ((h 1 (f ≫ g) ?_).trans he''.symm)).toTruncated
  · exact nerve.δ₂_mk₂_eq f g
  · exact nerve.δ₀_mk₂_eq f g
  · exact nerve.δ₁_mk₂_eq f g

end edges

section component

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {K : SSet.{max u v}}
  {p : K ⟶ SimplicialNerve C} {F : Subdiagram.Family p} (hF : F.IsClosed)

/-- The values of a diagram at a degenerate edge are identities. -/
theorem mk_arrowValue_degenerate (a : K _⦋0⦌) (i j : ULift.{v} (Fin 2)) {d : SimplexCategoryᵒᵖ}
    (w : (Chains i j).obj d) :
    (⟨_, _, arrowValue p (n := op ⦋1⦌) (K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a) i j w⟩ :
        Σ A B : C, (sHom A B).obj d) = ⟨objAt p a, objAt p a, sId (objAt p a) d⟩ := by
  refine (Subdiagram.mk_arrowValue_map p (n := op ⦋0⦌) (n' := op ⦋1⦌)
    (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a i j w).trans ?_
  suffices key : ∀ (k l : ULift.{v} (Fin 1)) (s : (Chains k l).obj d),
      (⟨_, _, arrowValue p (n := op ⦋0⦌) a k l s⟩ : Σ A B : C, (sHom A B).obj d) =
        ⟨objAt p a, objAt p a, sId (objAt p a) d⟩ from key _ _ _
  intro k l s
  obtain rfl : k = l := ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
  obtain rfl : s = Chains.id k d := Chains.ext fun m => by
    rw [Chains.id_obj]
    ext z
    obtain rfl : z = k := ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
    exact ⟨fun _ => rfl, fun _ => (s.obj m).left⟩
  rw [show arrowValue p (n := op ⦋0⦌) a k k (Chains.id k d) = sId _ d from
    (congrArg (sCast _ _) (map_app_id (valueAt p a) k d)).trans (sCast_sId _ d)]
  exact congrArg (fun b => (⟨objAt p b, objAt p b, sId (objAt p b) d⟩ :
    Σ A B : C, (sHom A B).obj d)) (Subdiagram.vert_zero a k)

/-- The homotopy from a subdiagram to the diagram has the maps of the family as components. -/
theorem cylinder_app_degenerate (a : K _⦋0⦌) :
    (Subdiagram.cylinder hF).app (op ⦋1⦌)
        (K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
      (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ (F.hom a)) := by
  let σ : (K ⊗ (Δ[1] : SSet.{max u v})).obj (op ⦋1⦌) :=
    (K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  let S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 2))) C :=
    (Subdiagram.cylinder hF).app (op ⦋1⦌) σ
  let i : ULift.{v} (Fin 2) := ⟨0⟩
  let j : ULift.{v} (Fin 2) := ⟨1⟩
  let w : (Chains i j).obj (op ⦋0⦌) :=
    homEquiv' (SimplicialThickening.mk i) ⟨j⟩ (edgePath i j (Fin.zero_le (1 : Fin 2)))
  have hv : ∀ k : ULift.{v} (Fin 2), (vert σ k).1 = a := fun k => by
    change K.map _ (K.map _ a) = a
    rw [← Functor.map_comp_apply, ← op_comp]
    exact (congrArg (fun θ => K.map θ a)
      (Subsingleton.elim (α := op ⦋0⦌ ⟶ op ⦋0⦌) _ (𝟙 _))).trans (Functor.map_id_apply K _ a)
  have h : (⟨_, _, (Subdiagram.lift hF.cylinder σ i j w)⟩ : Σ A B : C, (sHom A B).obj (op ⦋0⦌)) =
      ⟨F.obj a, objAt p a, constSimplex (F.hom a) (op ⦋0⦌)⟩ := by
    refine Subdiagram.sigma_eq_of_lift (ι' := F.hom a) (κ' := 𝟙 (objAt p a))
      (x' := sId (objAt p a) _) ?_ ?_ ((Subdiagram.mk_arrowValue_comp (fst K Δ[1]) σ i j w).trans
        (mk_arrowValue_degenerate a i j w))
      (hF.cylinder.cancel _ _ _) (Subdiagram.isLift_lift hF.cylinder σ i j w) ?_
    · exact (Subdiagram.mk_cylinderFamily_hom_zero F _ _ rfl).trans
        (congrArg (fun b => (⟨_, _, F.hom b⟩ : Σ A B : C, A ⟶ B)) (hv i))
    · exact (Subdiagram.mk_cylinderFamily_hom_one F _ _ (by exact Fin.zero_ne_one.symm)).trans
        (congrArg (fun b => (⟨_, _, 𝟙 (objAt p b)⟩ : Σ A B : C, A ⟶ B)) (hv j))
    · rw [constSimplex_id]
  have h' : (⟨S.obj ⟨i⟩, S.obj ⟨j⟩,
      (underlying S).map (edgePath i j (Fin.zero_le (1 : Fin 2)))⟩ : Σ A B : C, A ⟶ B) =
        ⟨F.obj a, objAt p a, F.hom a⟩ := by
    refine Eq.trans ?_ ((congrArg (fun t : Σ A B : C, (sHom A B).obj (op ⦋0⦌) =>
      (⟨t.1, t.2.1, (homEquiv' t.1 t.2.1).symm t.2.2⟩ : Σ A B : C, A ⟶ B)) h).trans ?_)
    · rw [underlying_map]
      rfl
    · dsimp only
      rw [constSimplex_zero, Equiv.symm_apply_apply]
  exact (eq_ofOrderFunctor_mk₁ S).trans (congrArg (fun t : Σ A B : C, A ⟶ B =>
    (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ t.2.2)) h')

end component

/-- The cylinder of the band, the shape of spectrum diagrams, has small sets of simplices. -/
theorem small_bandCylinder (n : SimplexCategoryᵒᵖ) :
    Small.{u} ((nerve InfinityCat.Band.{u + 1} ⊗ Δ[1] : SSet.{u + 1}).obj n) := by
  have : Small.{u} InfinityCat.Band.{u + 1} :=
    small_of_injective (β := ULift.{u} (ℕ × ℕ)) (f := fun x => ⟨x.down.1⟩)
      fun x y h => ULift.ext _ _ (Subtype.ext (congrArg ULift.down h))
  have : Small.{u} ((nerve InfinityCat.Band.{u + 1}).obj n) :=
    small_of_injective (β := Fin (n.unop.len + 1) → InfinityCat.Band.{u + 1})
      (f := fun x => x.obj) fun x y h => nerve.ext_of_isThin h
  have : Small.{u} ((Δ[1] : SSet.{u + 1}).obj n) :=
    small_of_injective (β := ULift.{u} (Fin (n.unop.len + 1) →o Fin 2))
      (f := fun s => ⟨stdSimplex.asOrderHom s⟩) fun s s' h => SSet.stdSimplex.ext _ _ fun k =>
        congrArg (fun r : ULift.{u} (Fin (n.unop.len + 1) →o Fin 2) => r.down k) h
  exact small_of_injective (β := (nerve InfinityCat.Band.{u + 1}).obj n ×
    (Δ[1] : SSet.{u + 1}).obj n) (f := fun x => (x.1, x.2))
    fun x y h => Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- The vertex of the band cylinder at which `Ω^∞` reads a spectrum diagram. -/
def lastTerm : (nerve InfinityCat.Band.{u} ⊗ Δ[1] : SSet.{u}) _⦋0⦌ :=
  (ι₁ : nerve InfinityCat.Band.{u} ⟶ nerve InfinityCat.Band.{u} ⊗ Δ[1]).app _
    (staircaseToBand.app _ (staircaseVertex 0))

/-- If spectrum diagrams of spaces have small subdiagrams around small families of simplices,
the objects under any space of `Ω^∞` have a small weakly initial set. -/
theorem exists_solutionSet_omegaInfinity
    (hC : ∀ p : (Λ[2, 2] : SSet.{u + 1}) ⟶ infinityCategoryOfSpaces.{u},
      ∃ (c : (Λ[2, 2] : SSet.{u + 1}) ⊗ Δ[1] ⟶ infinityCategoryOfSpaces.{u})
        (y : infinityCategoryOfSpaces.{u} _⦋0⦌),
        ι₁ ≫ c = p ∧ ι₀ ≫ c = const y ∧ InfinityCat.IsFinalCone c y)
    (hV : ∀ I : Type u, ∃ V : Set InfinityCat.Kan.{u}, Small.{u} V ∧
      ∀ p : nerve InfinityCat.Band.{u + 1} ⊗ Δ[1] ⟶ SimplicialNerve InfinityCat.Kan.{u},
        diagramVertex p ∈ (spectrumDiagrams infinityCategoryOfSpaces.{u}).obj (op ⦋0⦌) →
        ∀ s : I → Subdiagram.Element p, ∃ (F : Subdiagram.Family p) (hF : F.IsClosed),
          (∀ a, F.obj a ∈ V) ∧ (∀ a e, Function.Injective ((F.hom a).hom.app e)) ∧
            (∀ i, s i ∈ F.image) ∧ diagramVertex (Subdiagram.diagramMap hF) ∈
              (spectrumDiagrams infinityCategoryOfSpaces.{u}).obj (op ⦋0⦌))
    (c : infinityCategoryOfSpaces.{u} _⦋0⦌) :
    ∃ S : Set ((underObjects omegaInfinity.{u} c) _⦋0⦌), Small.{u} S ∧
      ∀ x, ∃ y ∈ S, Nonempty (Edge y x) := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  let D := spectrumDiagrams infinityCategoryOfSpaces.{u}
  let v₀ := lastTerm.{u + 1}
  obtain ⟨ψ, hψ, hlift⟩ := InfinityFoundations.exists_map_spectrumObjects hC
  have hΩ : ψ ≫ omegaInfinity.{u} = D.ι ≫ evalAt infinityCategoryOfSpaces.{u} v₀ := hψ
  have hΩv : ∀ (p : nerve InfinityCat.Band.{u + 1} ⊗ Δ[1] ⟶ infinityCategoryOfSpaces.{u})
      (hp : diagramVertex p ∈ D.obj (op ⦋0⦌)),
      omegaInfinity.{u}.app _ (ψ.app _ ⟨_, hp⟩) = p.app _ v₀ := fun p hp => by
    rw [← evalAt_app_diagramVertex p v₀]
    exact congrArg (fun φ : (D : SSet.{u + 1}) ⟶ infinityCategoryOfSpaces.{u} =>
      φ.app (op ⦋0⦌) ⟨diagramVertex p, hp⟩) hΩ
  let I : Type u := Σ e : ULift.{u} SimplexCategoryᵒᵖ, (c.obj ⟨⟨0⟩⟩).obj.obj e.down
  obtain ⟨V, hV₀, hV⟩ := hV I
  let T := {p : nerve InfinityCat.Band.{u + 1} ⊗ Δ[1] ⟶ SimplicialNerve InfinityCat.Kan.{u} //
    ∀ a, objAt p a ∈ V}
  have : Small.{u} T := Subdiagram.small_diagrams small_bandCylinder V
  let Q := Σ t : {t : T // diagramVertex t.1 ∈ D.obj (op ⦋0⦌)},
    (c.obj ⟨⟨0⟩⟩ ⟶ objAt t.1.1 v₀)
  let el : Q → (underObjects omegaInfinity.{u} c) _⦋0⦌ := fun q =>
    underObjects.ofEdge ((edgeOfHom (y := q.1.1.1.app _ v₀) q.2).ofEq rfl (hΩv _ q.1.2).symm)
  refine ⟨Set.range el, small_range _, fun x => ?_⟩
  obtain ⟨E, e, rfl⟩ := underObjects.exists_ofEdge_eq x
  -- a spectrum diagram over the spectrum
  obtain ⟨G, hG⟩ : ∃ G : (D : SSet.{u + 1}) _⦋0⦌, ψ.app _ G = E := by
    have := hlift 0
    have : IsEmpty ((∂Δ[0] : SSet.{u + 1}) _⦋0⦌) :=
      ⟨fun z => z.2 (fun i => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩)⟩
    obtain ⟨f₀⟩ := nonempty_hom_of_isEmpty (X := (∂Δ[0] : SSet.{u + 1})) (D : SSet.{u + 1})
    have sq : CommSq f₀ (∂Δ[0] : (Δ[0] : SSet.{u + 1}).Subcomplex).ι ψ
        (SSet.yonedaEquiv.symm E) := ⟨hom_ext_of_isEmpty_vertex _ _⟩
    exact ⟨SSet.yonedaEquiv sq.lift,
      (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv sq.fac_right).trans
        (Equiv.apply_symm_apply _ _))⟩
  obtain ⟨Gv, hGD⟩ := G
  obtain ⟨p, rfl⟩ : ∃ p, diagramVertex p = Gv := ⟨_, diagramVertex_homOfVertex_eq Gv⟩
  subst hG
  let e₀ : Edge c (p.app _ v₀) := e.ofEq rfl (hΩv p hGD)
  obtain ⟨f, hf⟩ := exists_edge_eq e₀
  obtain ⟨F, hF, hFV, hinj, hs, hFD⟩ := hV p hGD fun i =>
    ⟨v₀, i.1.down, f.hom.app i.1.down i.2⟩
  obtain ⟨g, hg⟩ := exists_lift_of_forall_mem_range (F.hom v₀).hom (hinj v₀) f.hom
    fun d z => hs ⟨⟨d⟩, z⟩
  let q := Subdiagram.diagramMap hF
  have hobj : ∀ a, objAt q a = F.obj a := Subdiagram.objAt_diagramMap hF
  let g' : c.obj ⟨⟨0⟩⟩ ⟶ F.obj v₀ := ObjectProperty.homMk g
  let t : T := ⟨q, fun a => (hobj a).symm ▸ hFV a⟩
  refine ⟨_, ⟨⟨⟨t, hFD⟩, g' ≫ eqToHom (hobj v₀).symm⟩, rfl⟩, ?_⟩
  -- the homotopy from the subdiagram as an edge of spectra
  let H := Subdiagram.cylinder hF
  have hend : ∀ (l : Fin 2) (r : nerve InfinityCat.Band.{u + 1} ⊗ Δ[1] ⟶ _),
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm l)) ≫ H = r →
      (MonoidalClosed.curry H).app _ (stdSimplex.obj₀Equiv.symm l) = diagramVertex r := by
    rintro l r rfl
    refine (diagramVertex_homOfVertex_eq _).symm.trans (congrArg diagramVertex ?_)
    exact InfinityFoundations.homOfVertex_curry_app H _
  have h₀ := hend 0 q (Subdiagram.ι₀_cylinder hF)
  have h₁ := hend 1 p (Subdiagram.ι₁_cylinder hF)
  have hr : Subcomplex.range (MonoidalClosed.curry H) ≤ D :=
    InfinityCat.range_le_fullSubcomplex _ fun s => by
      obtain ⟨l, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
      obtain rfl | rfl : l = 0 ∨ l = 1 := (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) l
      · rw [h₀]
        exact (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 hFD
      · rw [h₁]
        exact (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 hGD
  let r := Subcomplex.lift (MonoidalClosed.curry H) hr
  let a : Edge (ψ.app _ ⟨diagramVertex q, hFD⟩) (ψ.app _ ⟨diagramVertex p, hGD⟩) :=
    InfinityCat.edgeOfMap (r ≫ ψ)
      (congrArg (ψ.app _) (Subtype.ext h₀)) (congrArg (ψ.app _) (Subtype.ext h₁))
  have ha : (a.map omegaInfinity.{u}).edge =
      (ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ (F.hom v₀)) := by
    have hr' : (r ≫ ψ) ≫ omegaInfinity.{u} =
        lift (SSet.const v₀) (𝟙 Δ[1]) ≫ H :=
      (Category.assoc r ψ _).trans ((congrArg (r ≫ ·) hΩ).trans
        ((Category.assoc r D.ι _).symm.trans ((congrArg (· ≫ evalAt _ v₀)
          (Subcomplex.lift_ι (MonoidalClosed.curry H) hr)).trans
            ((InfinityCat.comp_evalAt (MonoidalClosed.curry H) v₀).trans
              (congrArg (lift (SSet.const v₀) (𝟙 Δ[1]) ≫ ·) (MonoidalClosed.uncurry_curry H))))))
    refine (SSet.yonedaEquiv_comp (r ≫ ψ) omegaInfinity.{u}).symm.trans
      ((congrArg SSet.yonedaEquiv hr').trans ?_)
    exact cylinder_app_degenerate hF v₀
  refine underObjects.nonempty_edge_ofEdge _ e a (homMk_comp_of_edge_eq (f := g') (g := F.hom v₀)
    ?_ ha ?_)
  · have key : ∀ {X Y Y' : InfinityCat.Kan.{u}} (h : Y = Y') (k : X ⟶ Y),
        (ofNerve InfinityCat.Kan.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ (k ≫ eqToHom h)) =
          (ofNerve InfinityCat.Kan.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ k) := by
      rintro X Y _ rfl k
      rw [eqToHom_refl, Category.comp_id]
    exact key _ g'
  · exact hf.trans (congrArg (fun k => (ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ k))
      (InducedCategory.hom_ext hg.symm))

end FoundationalLemmas.SigmaInfinity

end
