import Canon.Lemmas.HigherFusion.Ribbon.CoherentInverse
import Canon.Lemmas.HigherCat.ParallelPairsDiagonal
import Canon.Lemmas.HigherCat.CoherentReindexEval

/-!
# Families of values of an extension of a diagram of sets

Let a diagram of Kan complexes on a category `D` restrict along `Φ : D' ⥤ D` to a diagram of
sets, up to coherent weak equivalence, and let restriction of the transformations out of a
corepresented diagram lose nothing.  Then a natural family on `D'` of values at the elements of
the corepresented diagram is determined by its value at the universal element, and the families
correspond to the components of the value at the corepresenting object.

## Main results

* `HigherFusion.exists_valuesAt_eq_and_iff`
* `HigherFusion.natTrans_ext_of_isWeakEquivalence_reindex`
-/

open CategoryTheory Simplicial Opposite HigherCat MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace HigherFusion

variable {D D' : Type} [SmallCategory D] [SmallCategory D']

/-- The component of a coherent transformation has the values of its evaluations. -/
theorem component_app_vertex {F G : D ⥤ SSet.{0}} (φ : (coherentNat F G) _⦋0⦌) (d : D)
    (x : F.obj d _⦋0⦌) :
    (coherentNat.component φ d).app _ x = (coherentNat.evalAt d x).app _ φ := by
  have : Subsingleton ((Δ[0] : SSet.{0}) _⦋0⦌) :=
    ⟨fun s t => SSet.stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))⟩
  exact congrArg (fun a => (φ.1 0 (ComposableArrows.mk₀ d)).app (op ⦋0⦌) a)
    (Prod.ext (const_app_vertex (K := Δ[0]) x (SSet.stdSimplex.obj₀Equiv.symm 0)).symm
      (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)))

/-- A coherent transformation into a diagram of sets is strict on components. -/
def strictify {F : D ⥤ SSet.{0}} {V : D ⥤ Type}
    (φ : (coherentNat F (V ⋙ discrete)) _⦋0⦌) : F ⟶ V ⋙ discrete where
  app d := coherentNat.component φ d
  naturality d d' g := discrete_hom_ext fun x => by
    change (coherentNat.component φ d').app _ ((F.map g).app _ x) =
      ((V ⋙ discrete).map g).app _ ((coherentNat.component φ d).app _ x)
    rw [component_app_vertex, component_app_vertex,
      coherentNat.evalAt_map g (hasConstantPaths_discrete _) x]
    rfl

/-- The family of values of a point of the value at an object: at an element `p`, the value of its
image under the arrow that classifies `p`. -/
def valuesAt (Φ : D' ⥤ D) {G : D ⥤ SSet.{0}} {V : D' ⥤ Type}
    (c : (coherentNat (Φ ⋙ G) (V ⋙ discrete)) _⦋0⦌) {P : D ⥤ Type} {d₀ : D}
    (w : UniversalElement P d₀) (x : (G.obj d₀) _⦋0⦌) : Φ ⋙ P ⟶ V where
  app d := ↾fun p => ((strictify c).app d).app _ ((G.map (w.arrow p)).app _ x)
  naturality d d' f := by
    ext p
    change ((strictify c).app d').app _ ((G.map (w.arrow (P.map (Φ.map f) p))).app _ x) =
      V.map f (((strictify c).app d).app _ ((G.map (w.arrow p)).app _ x))
    rw [w.arrow_map_apply, G.map_comp]
    exact ConcreteCategory.congr_hom (congrArg (fun t => t.app (op ⦋0⦌))
      ((strictify c).naturality f)) ((G.map (w.arrow p)).app _ x)

/-- When restriction along `Φ` loses nothing out of a corepresented diagram of sets, the natural
families on `D'` with values in the sets are those of exactly one component of the value at the
corepresenting object. -/
theorem exists_valuesAt_eq_and_iff (Φ : D' ⥤ D) {G : D ⥤ SSet.{0}}
    (hG : ∀ d, SSet.KanComplex (G.obj d)) {V : D' ⥤ Type}
    (c : (coherentNat (Φ ⋙ G) (V ⋙ discrete)) _⦋0⦌)
    (hc : ∀ d, IsWeakEquivalence (coherentNat.component c d))
    {P : D ⥤ Type} {k : D'} (w : UniversalElement P (Φ.obj k))
    (h : IsWeakEquivalence (coherentNat.reindex Φ (P ⋙ discrete) G)) :
    (∀ x y, SSet.π₀.mk x = SSet.π₀.mk y ↔ valuesAt Φ c w x = valuesAt Φ c w y) ∧
      ∀ θ, ∃ x, valuesAt Φ c w x = θ := by
  let α := strictify c
  obtain ⟨v, -, hv⟩ := coherentNat.exists_isWeakEquivalence_component α (𝟙 (Φ ⋙ G)) hc
    (fun d => isWeakEquivalence_id _) (fun d => hG _)
  let s : ∀ d, V.obj d → (G.obj (Φ.obj d)) _⦋0⦌ := fun d u =>
    (coherentNat.evalAt (F := V ⋙ discrete) d u).app _ v
  have hsα : ∀ d (y : (G.obj (Φ.obj d)) _⦋0⦌),
      SSet.π₀.mk (s d ((α.app d).app _ y)) = SSet.π₀.mk y := fun d y => by
    have h1 := congrArg (SSet.mapπ₀ (coherentNat.evalAt (G := Φ ⋙ G) d y)) hv
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h1
    have h2 : (coherentNat.evalAt (G := Φ ⋙ G) d y).app _ (coherentNat.ofNatTrans (𝟙 (Φ ⋙ G))) =
        y := by
      rw [← component_app_vertex, coherentNat.component_ofNatTrans]
      rfl
    have h3 : (coherentNat.evalAt (G := Φ ⋙ G) d y).app _
        ((coherentNat.precomp α (Φ ⋙ G)).app _ v) = s d ((α.app d).app _ y) :=
      congrArg (fun t => t.app _ v) (coherentNat.precomp_evalAt (G := Φ ⋙ G) α d y)
    exact (congrArg SSet.π₀.mk h3).symm.trans (h1.trans (congrArg SSet.π₀.mk h2))
  have hαs : ∀ d (u : V.obj d), (α.app d).app _ (s d u) = u := fun d u => by
    obtain ⟨z, hz⟩ := (hc d).bijective_mapπ₀.2 (SSet.π₀.mk u)
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective z
    rw [SSet.mapπ₀_mk] at hz
    have hy : (α.app d).app _ y = u :=
      congrArg (discreteHomEquiv (𝟙 (discrete.obj (V.obj d)))) hz
    calc (α.app d).app _ (s d u)
        = (α.app d).app _ (s d ((α.app d).app _ y)) := by rw [hy]
      _ = (α.app d).app _ y := congrArg (discreteHomEquiv (α.app d)) (hsα d y)
      _ = u := hy
  let lift : (Φ ⋙ P ⟶ V) → (coherentNat (Φ ⋙ P ⋙ discrete) (Φ ⋙ G)) _⦋0⦌ := fun t =>
    (coherentNat.precomp (Functor.whiskerRight t discrete) (Φ ⋙ G)).app _ v
  have hlift : ∀ t d (p : P.obj (Φ.obj d)),
      (α.app d).app _ ((coherentNat.evalAt (F := Φ ⋙ P ⋙ discrete) d p).app _ (lift t)) =
        t.app d p := fun t d p => by
    rw [show (coherentNat.evalAt (F := Φ ⋙ P ⋙ discrete) d p).app _ (lift t) = s d (t.app d p) from
      congrArg (fun u => u.app _ v)
        (coherentNat.precomp_evalAt (G := Φ ⋙ G) (Functor.whiskerRight t discrete) d p)]
    exact hαs d _
  have hvalues : ∀ (b : (coherentNat (P ⋙ discrete) G) _⦋0⦌) d (p : P.obj (Φ.obj d)),
      (α.app d).app _ ((G.map (w.arrow p)).app _
          ((coherentNat.evalAt (F := P ⋙ discrete) (Φ.obj k) w.elt).app _ b)) =
        (α.app d).app _ ((coherentNat.evalAt (F := P ⋙ discrete) (Φ.obj d) p).app _ b) :=
    fun b d p => congrArg (discreteHomEquiv (α.app d))
      ((coherentNat.π₀_mk_evalAt_map (F := P ⋙ discrete) b (w.arrow p) w.elt).symm.trans
        (congrArg (fun q => SSet.π₀.mk
          ((coherentNat.evalAt (F := P ⋙ discrete) (Φ.obj d) q).app _ b)) (w.map_arrow p)))
  have hsurj : ∀ θ : Φ ⋙ P ⟶ V, ∃ x, valuesAt Φ c w x = θ := fun θ => by
    obtain ⟨z, hz⟩ := h.bijective_mapπ₀.2 (SSet.π₀.mk (lift θ))
    obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective z
    rw [SSet.mapπ₀_mk] at hz
    refine ⟨(coherentNat.evalAt (F := P ⋙ discrete) (Φ.obj k) w.elt).app _ b, ?_⟩
    ext d p
    refine (hvalues b d p).trans (Eq.trans ?_ (hlift θ d p))
    exact (congrArg (fun u => (α.app d).app _ (u.app _ b))
        (coherentNat.reindex_evalAt Φ (P ⋙ discrete) G d p).symm).trans
      (congrArg (fun z => discreteHomEquiv (α.app d)
        (SSet.mapπ₀ (coherentNat.evalAt (F := Φ ⋙ P ⋙ discrete) (G := Φ ⋙ G) d p) z)) hz)
  refine ⟨fun x y => ⟨fun hxy => ?_, fun hxy => ?_⟩, hsurj⟩
  · ext d p
    exact congrArg (fun z => discreteHomEquiv (α.app d) (SSet.mapπ₀ (G.map (w.arrow p)) z)) hxy
  · have e : (α.app k).app _ ((G.map (w.arrow w.elt)).app _ x) =
        (α.app k).app _ ((G.map (w.arrow w.elt)).app _ y) :=
      congrArg (fun θ : Φ ⋙ P ⟶ V => θ.app k w.elt) hxy
    rw [w.arrow_elt, G.map_id] at e
    refine (hc k).bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    exact congrArg SSet.π₀.mk e

/-- When restriction along `Φ` loses nothing out of a corepresented diagram of sets, a natural
family of values of a restriction to sets is determined at the universal element. -/
theorem natTrans_ext_of_isWeakEquivalence_reindex (Φ : D' ⥤ D) {G : D ⥤ SSet.{0}}
    (hG : ∀ d, SSet.KanComplex (G.obj d)) {V : D' ⥤ Type}
    (c : (coherentNat (Φ ⋙ G) (V ⋙ discrete)) _⦋0⦌)
    (hc : ∀ d, IsWeakEquivalence (coherentNat.component c d))
    {P : D ⥤ Type} {k : D'} (w : UniversalElement P (Φ.obj k))
    (h : IsWeakEquivalence (coherentNat.reindex Φ (P ⋙ discrete) G))
    (θ θ' : Φ ⋙ P ⟶ V) (he : θ.app k w.elt = θ'.app k w.elt) : θ = θ' := by
  obtain ⟨hi, hs⟩ := exists_valuesAt_eq_and_iff Φ hG c hc w h
  obtain ⟨x, rfl⟩ := hs θ
  obtain ⟨y, rfl⟩ := hs θ'
  refine (hi x y).1 ((hc k).bijective_mapπ₀.1 ?_)
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  refine congrArg SSet.π₀.mk ?_
  change ((strictify c).app k).app _ ((G.map (w.arrow w.elt)).app _ x) =
    ((strictify c).app k).app _ ((G.map (w.arrow w.elt)).app _ y) at he
  rwa [w.arrow_elt, G.map_id] at he

end HigherFusion

end
