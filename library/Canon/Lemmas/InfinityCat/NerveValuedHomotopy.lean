import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.SSet.FunctorComplexVertex

/-!
# Functor complexes into nerves

The homotopy category of `Fun(X, N D)` evaluates at each vertex of `X` to `D`, and an edge of
`X` gives a natural transformation between the evaluations.  So an isomorphism in that homotopy
category is a family of isomorphisms of `D`, natural along the edges of `X`, and conversely a
natural transformation between functors gives a morphism of the homotopy category.

## Main definitions

* `InfinityCat.valueFunctor x`: evaluation at a vertex.
* `InfinityCat.edgeNatTrans e`: the transformation of an edge.
* `InfinityCat.functorOfMap P`: the functor of a map between nerves, the universes of the homs
  of the two categories being free.
-/

universe w v

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

noncomputable section

namespace InfinityCat

/-! ### Edges of functor complexes -/

/-- An edge of `Fun(K, X)` is a homotopy between the maps that its ends name, whose components
are the values of the edge at the vertices of `K`. -/
theorem exists_homotopy_of_edge {K X : SSet.{w}} {v v' : ((ihom K).obj X) _⦋0⦌}
    (h : Edge v v') :
    ∃ H : K ⊗ Δ[1] ⟶ X, ι₀ ≫ H = homOfVertex v ∧ ι₁ ≫ H = homOfVertex v' ∧ ∀ k : K _⦋0⦌,
      (evalAt X k).app _ h.edge = yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H) := by
  let e : (Δ[1] : SSet.{w}) ⟶ (ihom K).obj X := yonedaEquiv.symm h.edge
  have he : ∀ (j : Fin 2) (r : ((ihom K).obj X) _⦋0⦌), ((ihom K).obj X).δ j h.edge = r →
      (K ◁ stdSimplex.δ j) ≫ uncurry e = uncurry (yonedaEquiv.symm r) := by
    intro j r hr
    rw [← uncurry_natural_left]
    refine congrArg uncurry (yonedaEquiv.injective ?_)
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hr
  refine ⟨uncurry e, ?_, ?_, fun k => ?_⟩
  · refine Eq.trans ?_ (congrArg (fun f => lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ f)
      (he 1 v h.src_eq))
    rw [← Category.assoc]
    refine congrArg (· ≫ uncurry e) ?_
    apply CartesianMonoidalCategory.hom_ext
    · rw [ι₀_fst, Category.assoc, whiskerLeft_fst, lift_fst]
    · rw [ι₀_snd, Category.assoc, whiskerLeft_snd, stdSimplex.δ_one_eq_const, SSet.comp_const,
        SSet.comp_const]
  · refine Eq.trans ?_ (congrArg (fun f => lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ f)
      (he 0 v' h.tgt_eq))
    rw [← Category.assoc]
    refine congrArg (· ≫ uncurry e) ?_
    apply CartesianMonoidalCategory.hom_ext
    · rw [ι₁_fst, Category.assoc, whiskerLeft_fst, lift_fst]
    · rw [ι₁_snd, Category.assoc, whiskerLeft_snd, stdSimplex.δ_zero_eq_const, SSet.comp_const,
        SSet.comp_const]
  · refine Eq.trans ?_ (congrArg yonedaEquiv ?_ :
      yonedaEquiv (e ≫ evalAt X k) = _)
    · rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    · rw [evalAt, uncurry_eq, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ (ihom.ev K).app X) ?_
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, SSet.comp_const, Category.assoc, whiskerLeft_fst, lift_fst]
      · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, whiskerLeft_snd,
          lift_snd_assoc, Category.id_comp]

/-! ### Evaluation at vertices -/

section Value

variable {X : SSet.{w}} {D : Type w} [Category.{w} D]

/-- The value at a vertex `x` of a vertex of `Fun(X, N D)`. -/
def valueObj (x : X _⦋0⦌) (v : ((ihom X).obj (nerve D)) _⦋0⦌) : D :=
  nerveEquiv ((evalAt (nerve D) x).app _ v)

/-- Evaluation at a vertex, on the homotopy category of `Fun(X, N D)`. -/
def valueFunctor (x : X _⦋0⦌) :
    ((truncation 2).obj ((ihom X).obj (nerve D))).HomotopyCategory ⥤ D :=
  Truncated.HomotopyCategory.lift (fun v => valueObj x v)
    (fun e => nerve.homEquiv ((Edge.ofTruncated e).map (evalAt (nerve D) x)))
    (fun v => by
      refine Eq.trans (congrArg nerve.homEquiv (Edge.ext ?_)) (nerve.homEquiv_id _)
      exact (congrArg Edge.edge (Edge.map_id (X := (ihom X).obj (nerve D)) v (evalAt (nerve D) x))))
    (fun {_ _ _ e₀₁ e₁₂ e₀₂} h => nerve.homEquiv_comp ((Edge.CompStruct.ofTruncated (X := (ihom X).obj (nerve D))
      (e₀₁ := Edge.ofTruncated (X := (ihom X).obj (nerve D)) e₀₁)
      (e₁₂ := Edge.ofTruncated (X := (ihom X).obj (nerve D)) e₁₂)
      (e₀₂ := Edge.ofTruncated (X := (ihom X).obj (nerve D)) e₀₂) h).map (evalAt (nerve D) x)))

/-- The value functor sends the class of an edge to the morphism of its value. -/
theorem valueFunctor_map_homMk (x : X _⦋0⦌)
    {v v' : ((truncation 2).obj ((ihom X).obj (nerve D))).obj (op ⟨⦋0⦌, by simp⟩)}
    (h : Truncated.Edge v v') :
    (valueFunctor x).map (Truncated.HomotopyCategory.homMk h) =
      nerve.homEquiv ((Edge.ofTruncated (X := (ihom X).obj (nerve D)) h).map
        (evalAt (nerve D) x)) :=
  Category.id_comp _

/-- The edge between the values at the ends of an edge `e` of a vertex of `Fun(X, N D)`. -/
def valueEdge {x x' : X _⦋0⦌} (e : Edge x x') (v : ((ihom X).obj (nerve D)) _⦋0⦌) :
    (nerve D).Edge ((evalAt (nerve D) x).app _ v) ((evalAt (nerve D) x').app _ v) :=
  (e.map (homOfVertex v)).ofEq (evalAt_app_eq_homOfVertex_app v x).symm
    (evalAt_app_eq_homOfVertex_app v x').symm

/-- The values of an edge of `Fun(X, N D)` commute with the values of its ends along an edge of
`X`. -/
theorem homEquiv_map_evalAt_comp_valueEdge {x x' : X _⦋0⦌} (e : Edge x x')
    {v v' : ((ihom X).obj (nerve D)) _⦋0⦌} (h : Edge v v') :
    nerve.homEquiv (h.map (evalAt (nerve D) x)) ≫ nerve.homEquiv (valueEdge e v') =
      nerve.homEquiv (valueEdge e v) ≫ nerve.homEquiv (h.map (evalAt (nerve D) x')) := by
  obtain ⟨H, h₀, h₁, hH⟩ := exists_homotopy_of_edge h
  have key := homEquiv_map_comp_componentEdge H h₀ h₁ e
  have conj : ∀ {p q p' q' : (nerve D) _⦋0⦌} (a : (nerve D).Edge p q) (hp : p = p') (hq : q = q'),
      nerve.homEquiv (a.ofEq hp hq) = eqToHom (by rw [hp]) ≫ nerve.homEquiv a ≫
        eqToHom (by rw [hq]) := by
    intro p q p' q' a hp hq
    subst hp hq
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact congrArg nerve.homEquiv (Edge.ext rfl)
  have hc : ∀ k, h.map (evalAt (nerve D) k) = (componentEdge H h₀ h₁ k).ofEq
      (evalAt_app_eq_homOfVertex_app v k).symm (evalAt_app_eq_homOfVertex_app v' k).symm :=
    fun k => Edge.ext ((hH k).trans (component_eq_app_σ H k))
  rw [hc, hc, valueEdge, valueEdge, conj, conj, conj, conj]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [reassoc_of% key]

/-- An edge of `X` gives a natural transformation between the evaluations at its ends. -/
def edgeNatTrans {x x' : X _⦋0⦌} (e : Edge x x') :
    (valueFunctor x : ((truncation 2).obj ((ihom X).obj (nerve D))).HomotopyCategory ⥤ D) ⟶
      valueFunctor x' :=
  Truncated.HomotopyCategory.mkNatTrans (fun v => nerve.homEquiv (valueEdge e v)) fun _ _ h => by
    refine Eq.trans (congrArg (· ≫ _) (valueFunctor_map_homMk x h)) ?_
    refine Eq.trans (homEquiv_map_evalAt_comp_valueEdge e
      (Edge.ofTruncated (X := (ihom X).obj (nerve D)) h)) ?_
    exact (congrArg (_ ≫ ·) (valueFunctor_map_homMk x' h)).symm

/-- The natural transformation of an edge at a vertex of `Fun(X, N D)`. -/
theorem edgeNatTrans_app {x x' : X _⦋0⦌} (e : Edge x x') (v : ((ihom X).obj (nerve D)) _⦋0⦌) :
    (edgeNatTrans e).app (Truncated.HomotopyCategory.mk v) = nerve.homEquiv (valueEdge e v) :=
  Truncated.HomotopyCategory.mkNatTrans_app_mk _ _ _

end Value

/-! ### Maps between nerves -/

section Functors

variable {A : Type w} [Category.{v} A] {D : Type (max w v)} [Category.{max w v} D]

/-- The functor of a map between nerves. -/
def functorOfMap (P : nerve A ⟶ nerve D) : A ⥤ D where
  obj a := nerveEquiv (P.app (op ⦋0⦌) (nerveEquiv.symm a))
  map f := nerve.homEquiv ((nerve.edgeMk f).map P)
  map_id a := by
    refine Eq.trans (congrArg nerve.homEquiv ?_) (nerve.homEquiv_id _)
    rw [nerve.edgeMk_id]
    exact Edge.map_id (X := nerve A) _ P
  map_comp {a b c} f g := (nerve.homEquiv_comp
    (((nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl).some.map P)).symm

end Functors

end InfinityCat
