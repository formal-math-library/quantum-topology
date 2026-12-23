import Canon.InfinityCat.DerivedCategory
import Canon.Lemmas.InfinityCat.DerivedRectification.FirstVertex
import Canon.Lemmas.InfinityCat.DerivedRectification.Functor
import Canon.Lemmas.InfinityCat.DerivedRectification.SmallHomNerve

/-!
# Rectifying strings of chain maps

On the simplices of the derived infinity-category that come from strings of chain maps of fibrant
complexes, the maps from first vertices to totalisations are natural.  So the first vertex map of
the nerve of fibrant complexes, read as a functor, maps by quasi-isomorphisms to the
rectification.
-/

universe v u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet CochainComplex.HomComplex

noncomputable section

namespace InfinityCat.DerivedRectification

open DGNerve EnrichedDGCategory

variable {A : Type u} [Category.{v} A] [Abelian A] {n l : ℕ}

/-- The simplex of a string of fibrant complexes. -/
abbrev stringSimplex (F : ComposableArrows (IsFibrantComplex A).FullSubcategory n) :
    Simplex ℤ (ChainComplex A ℤ) n :=
  ((derivedOfFibrant A).app (op ⦋n⦌) F).1

/-- On strings of chain maps the section of the first vertex is natural. -/
theorem section_restrictTotal (F : ComposableArrows (IsFibrantComplex A).FullSubcategory n)
    (θ : Fin (l + 1) →o Fin (n + 1)) :
    firstVertexSection (stringSimplex F) ≫ restrictTotal (stringSimplex F) θ =
      (ChainComplex.cochainComplexEquivalence A).functor.map
          (F.map (homOfLE (Fin.zero_le (θ 0)))).hom ≫
        firstVertexSection ((stringSimplex F).map θ) := by
  refine HomologicalComplex.hom_ext _ _ fun p => totalX_ext _ fun k c hc s _ => ?_
  have hm := hc.isMonotoneUpTo
  have h₁ : IsMonotoneUpTo (append 0 (fun _ => 0) c) (k + 1) := by
    have := isMonotoneUpTo_append (r := 0) (v := fun _ => (0 : Fin (l + 1)))
      (fun _ _ _ _ => le_rfl) hm (Fin.zero_le _)
    rwa [Nat.zero_add] at this
  have h₂ : IsMonotoneUpTo (append 0 (fun _ => 0) (θ ∘ c)) (k + 1) := by
    have := isMonotoneUpTo_append (r := 0) (v := fun _ => (0 : Fin (n + 1)))
      (fun _ _ _ _ => le_rfl) (hm.map θ) (Fin.zero_le _)
    rwa [Nat.zero_add] at this
  have hk : c k = append 0 (fun _ => 0) c (k + 1) := by simp [append]
  have hk' : θ (c k) = append 0 (fun _ => 0) (θ ∘ c) (k + 1) := by simp [append]
  refine (Category.assoc _ _ _).trans ((congrArg ((firstVertexSection (stringSimplex F)).f p ≫ ·)
    (restrictX_component (stringSimplex F) θ hm rfl p s)).trans ?_)
  refine (firstVertexSection_component (stringSimplex F) (hm.map θ) rfl p s).trans ?_
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans
    (congrArg (((ChainComplex.cochainComplexEquivalence A).functor.map
      (F.map (homOfLE (Fin.zero_le (θ 0)))).hom).f p ≫ ·)
    ((firstVertexSection_component ((stringSimplex F).map θ) hm rfl p s).trans
      (entry_map (stringSimplex F) θ h₁ rfl hk p s)))).symm
  by_cases hs : s = p + 1 - ((k + 1 : ℕ) : ℤ)
  swap
  · rw [entry_eq_zero_of_degree _ hs, entry_eq_zero_of_degree _ hs]
    exact comp_zero.symm
  have hq : p + -(k : ℤ) = s := by omega
  have hl : IsChain (0 : Fin (n + 1)) (θ (c k))
      (fun t : Fin k => append 0 (fun _ => 0) (θ ∘ c) (t + 1)) := by
    rw [hk']; exact h₂.isChain
  have hr : IsChain (θ 0) (θ (c k))
      (fun t : Fin k => (θ ∘ append 0 (fun _ => 0) c) (t + 1)) := by
    rw [hk]; exact (h₁.map θ).isChain
  refine (entry_succ (stringSimplex F) h₂ rfl hk' _ (fun _ => rfl) hl p s hq).trans
    (Eq.trans ?_ (congrArg (((ChainComplex.cochainComplexEquivalence A).functor.map
      (F.map (homOfLE (Fin.zero_le (θ 0)))).hom).f p ≫ ·)
      (entry_succ (stringSimplex F) (h₁.map θ) rfl (congrArg θ hk) _ (fun _ => rfl) hr p s
        hq)).symm)
  cases k with
  | zero =>
    obtain rfl : p = s := by omega
    change (Cochain.ofHom ((ChainComplex.cochainComplexEquivalence A).functor.map
        (F.map (homOfLE _)).hom)).v p p _ = _ ≫ (Cochain.ofHom
      ((ChainComplex.cochainComplexEquivalence A).functor.map (F.map (homOfLE _)).hom)).v p p _
    refine (Cochain.ofHom_v _ p).trans (Eq.trans ?_
      (congrArg (_ ≫ ·) (Cochain.ofHom_v _ p)).symm)
    refine (congrArg (fun m => HomologicalComplex.Hom.f
      ((ChainComplex.cochainComplexEquivalence A).functor.map m) p) ?_).trans
        (HomologicalComplex.congr_hom ((ChainComplex.cochainComplexEquivalence A).functor.map_comp
          _ _) p)
    have key : ∀ {x y z : Fin (n + 1)} (h : x ≤ y) (h' : y ≤ z),
        (F.map (homOfLE (h.trans h'))).hom = (F.map (homOfLE h)).hom ≫ (F.map (homOfLE h')).hom :=
      fun h h' => congrArg (fun m => m.hom) (F.map_comp (homOfLE h) (homOfLE h'))
    exact key _ _
  | succ k =>
    refine Eq.trans (b := 0) ?_ (Eq.trans comp_zero.symm (congrArg (_ ≫ ·) ?_))
    · rfl
    · rfl

/-- On strings of chain maps the section of the first vertex is natural, for the maps to a simplex
equal to a restriction. -/
theorem section_totalMap (F : ComposableArrows (IsFibrantComplex A).FullSubcategory n)
    (θ : Fin (l + 1) →o Fin (n + 1)) {z : Simplex ℤ (ChainComplex A ℤ) l}
    (h : z = (stringSimplex F).map θ) :
    firstVertexSection (stringSimplex F) ≫ totalMap (stringSimplex F) θ z h =
      (ChainComplex.cochainComplexEquivalence A).functor.map
          (F.map (homOfLE (Fin.zero_le (θ 0)))).hom ≫
        eqToHom (congrArg (fun s => reindexUp A (Simplex.obj s 0)) h.symm) ≫
          firstVertexSection z := by
  subst h
  rw [totalMap_rfl]
  exact (section_restrictTotal F θ).trans (congrArg (_ ≫ ·) (Category.id_comp _).symm)

variable (A) in
/-- The first vertex of a string of fibrant complexes, as a functor. -/
def firstObjectFunctor :
    (nerve (IsFibrantComplex A).FullSubcategory).Elements ⥤
      (IsFibrantComplex A).FullSubcategory where
  obj c := c.2.obj 0
  map {c c'} f := c.2.map (homOfLE (Fin.zero_le (f.1.unop.toOrderHom 0))) ≫
    eqToHom (congrArg (fun F : ComposableArrows _ c'.1.unop.len => F.obj 0) f.2)
  map_id c := by
    exact (congrArg (· ≫ _) (c.2.map_id (0 : Fin (c.1.unop.len + 1)))).trans (Category.id_comp _)
  map_comp {c c' c''} f g := by
    obtain ⟨l', F'⟩ := c'
    obtain ⟨l'', F''⟩ := c''
    obtain ⟨θ, hθ⟩ := f
    obtain ⟨θ', hθ'⟩ := g
    dsimp only at θ θ' hθ hθ' ⊢
    change (nerve _).map θ c.2 = F' at hθ
    subst hθ
    change (nerve _).map θ' ((nerve _).map θ c.2) = F'' at hθ'
    subst hθ'
    refine (Category.comp_id _).trans (Eq.trans ?_ (congrArg₂ (· ≫ ·) (Category.comp_id _).symm
      (Category.comp_id _).symm))
    exact (congrArg c.2.map (Subsingleton.elim _ _)).trans (c.2.map_comp _ _)

variable (A) in
/-- The section of the first vertex, from the first object to the rectification. -/
def stringComparison :
    firstObjectFunctor A ⟶ CategoryOfElements.map (derivedOfFibrant A) ⋙ rectification A where
  app c := ObjectProperty.homMk
    ((ChainComplex.cochainComplexEquivalence A).unit.app (c.2.obj 0).obj ≫
      (ChainComplex.cochainComplexEquivalence A).inverse.map
        (firstVertexSection (stringSimplex c.2)))
  naturality {c c'} f := by
    obtain ⟨l', F'⟩ := c'
    obtain ⟨θ, hθ⟩ := f
    dsimp only at θ hθ
    change (nerve _).map θ c.2 = F' at hθ
    subst hθ
    refine ObjectProperty.hom_ext _ ?_
    let e := ChainComplex.cochainComplexEquivalence A
    change ((c.2.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0)))) ≫ 𝟙 _).hom ≫
        e.unit.app _ ≫ e.inverse.map _ =
      (e.unit.app _ ≫ e.inverse.map (firstVertexSection (stringSimplex c.2))) ≫
        e.inverse.map (totalMap (stringSimplex c.2) θ.unop.toOrderHom _ _)
    rw [Category.comp_id]
    have hu := e.unit.naturality (c.2.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0)))).hom
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (e.unit.app _ ≫ ·) ((congrArg e.inverse.map
      (section_totalMap c.2 θ.unop.toOrderHom _)).symm.trans (e.inverse.map_comp _ _)))
    refine Eq.trans ?_ (congrArg (e.unit.app _ ≫ ·) ((congrArg e.inverse.map
      (congrArg (_ ≫ ·) (Category.id_comp _))).trans (e.inverse.map_comp _ _)).symm)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hu).trans (Category.assoc _ _ _))

/-- The comparison is a quasi-isomorphism at each string. -/
theorem quasiIso_stringComparison_app
    (c : (nerve (IsFibrantComplex A).FullSubcategory).Elements) :
    QuasiIso ((stringComparison A).app c).hom := by
  have : QuasiIso (firstVertexSection (stringSimplex c.2)) :=
    (firstVertexEquiv (stringSimplex c.2)).symm.quasiIso_hom
  exact quasiIso_comp (hφ := inferInstance)
    (hφ' := quasiIso_inverse_map (firstVertexSection (stringSimplex c.2)))
    ((ChainComplex.cochainComplexEquivalence A).unit.app (c.2.obj 0).obj) _

end InfinityCat.DerivedRectification
