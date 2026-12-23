import Canon.InfinityCat.CommutativeModules

/-!
# Modules by insertion

Let `K` lie over pointed finite sets and let objects of `K` be pushed along semi-inert maps out of
their pointed set, the null maps sending everything to a section.  A map from `K` to `C` over
pointed finite sets that sends inert pushes to coCartesian edges then makes every object of `K` a
module over the algebra given by the section: its value at a semi-inert map is the value of the
pushed object (Lurie, *Higher algebra*, Definition 3.3.3.8).

## Main definitions and results

* `InfinityCat.algebraOfOperadMap`: the algebra of a map of operads on pointed finite sets.
* `InfinityCat.commutativeModules.insertion`: the modules over it given by the pushes, with
  `insertion_proj`, `insertion_forget` and `section_comp_insertion`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}

/-- The commutative algebra given by a map of operads on pointed finite sets. -/
noncomputable def algebraOfOperadMap {s : NFin.{u} ⟶ C}
    (hs : IsOperadMap (𝟙 NFin.{u}) q s) :
    (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌ :=
  ⟨homVertexEquiv NFin.{u} C s,
    (vertex_mem_fibre_iff _ _ _).2 (congrArg (homVertexEquiv NFin.{u} _) hs.1),
    (vertex_mem_fullSubcomplex_iff _).2 (by
      change IsOperadMap _ _ ((homVertexEquiv _ _).symm (homVertexEquiv _ _ s))
      rw [Equiv.symm_apply_apply]
      exact hs)⟩

/-- The map of operads of the algebra of a map of operads. -/
theorem algebraSection_algebraOfOperadMap {s : NFin.{u} ⟶ C}
    (hs : IsOperadMap (𝟙 NFin.{u}) q s) : algebraSection q (algebraOfOperadMap hs) = s :=
  (homVertexEquiv _ _).symm_apply_apply _

/-- Evaluation of a constant algebra is its map of operads. -/
theorem algebraEval_app_const (A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌)
    {X : SSet.{u}} {Δ : SimplexCategoryᵒᵖ} (x : X.obj Δ) (t : NFin.{u}.obj Δ) :
    (algebraEval q).app Δ ((SSet.const A : X ⟶ _).app Δ x, t) = (algebraSection q A).app Δ t :=
  rfl

namespace commutativeModules

variable {K : SSet.{u}} {k : K ⟶ NFin.{u}}
  (push : (matchedPairs k semiInertArrows.source : SSet.{u}) ⟶ K) (sec : NFin.{u} ⟶ K)
  (Φ : K ⟶ C)
  (hproj : push ≫ Φ ≫ q =
    (matchedPairs k semiInertArrows.source).ι ≫ snd _ _ ≫ semiInertArrows.target)
  (hnull : ∀ Δ (p : (matchedPairs k semiInertArrows.source : SSet.{u}).obj Δ),
    p.1.2 ∈ semiInertArrows.null.obj Δ →
      Φ.app Δ (push.app Δ p) = Φ.app Δ (sec.app Δ (semiInertArrows.target.app Δ p.1.2)))
  (hinert : ∀ (x : K _⦋0⦌) (p : (matchedPairs k semiInertArrows.source : SSet.{u}) _⦋1⦌),
    p.1.1 = K.σ 0 x → NFin.IsInertEdge (semiInertArrows.target.app _ p.1.2) →
      IsCoCartesianEdge q (Φ.app _ (push.app _ p)))
  (hsec : IsOperadMap (𝟙 NFin.{u}) q (sec ≫ Φ))

/-- The simplex of modules given by the pushes of a simplex of `K`. -/
noncomputable def insertionSimplex {n : SimplexCategory} (x : stdSimplex.{u}.obj n ⟶ K) :
    CommutativeModuleSimplex q n where
  chain := x ≫ k
  algebra := SSet.const (algebraOfOperadMap hsec)
  map := matchedPairs.map x k semiInertArrows.source ≫ push ≫ Φ
  map_proj := by
    rw [Category.assoc, Category.assoc, hproj]
    rfl
  map_null Δ p hp := by
    rw [algebraEval_app_const, algebraSection_algebraOfOperadMap]
    exact hnull Δ _ hp
  map_inert v p hv hp := hinert (x.app _ v) _
    ((congrArg (x.app _) hv).trans (NatTrans.naturality_apply x (SimplexCategory.σ 0).op v)) hp

/-- **Modules by insertion**: every object of `K` is, by its pushes, a module over the algebra of
the section. -/
noncomputable def insertion :
    K ⟶ (commutativeModulesOver q (algebraOfOperadMap hsec) : SSet.{u}) :=
  Subcomplex.lift
    { app := fun _ => TypeCat.ofHom fun x =>
        insertionSimplex push sec Φ hproj hnull hinert hsec (SSet.yonedaEquiv.symm x)
      naturality := fun m n α => by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        have e : SSet.yonedaEquiv.symm (K.map α x) = stdSimplex.map α.unop ≫
          SSet.yonedaEquiv.symm x :=
          SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans
            (SSet.yonedaEquiv_naturality α.unop _ ▸
              congrArg (K.map α) (Equiv.apply_symm_apply SSet.yonedaEquiv x).symm))
        refine CommutativeModuleSimplex.ext ?_ ?_ fun Δ p p' h => ?_
        · exact (congrArg (· ≫ k) e).trans (Category.assoc _ _ _)
        · exact (comp_const _ _).symm
        · refine congrArg (fun z => Φ.app Δ (push.app Δ z)) (Subtype.ext ?_)
          refine Prod.ext ?_ (congrArg Prod.snd h :)
          exact (congrArg (fun φ => φ.app Δ p.1.1) e).trans
            (congrArg (fun a => (SSet.yonedaEquiv.symm x).app Δ ((stdSimplex.map α.unop).app Δ a))
              (congrArg Prod.fst h)) }
    (range_le_fibre _ _ _ (by
      ext n x
      rfl))

/-- The modules by insertion lie over the pointed sets of the objects. -/
theorem insertion_proj :
    insertion push sec Φ hproj hnull hinert hsec ≫ commutativeModulesOver.proj q _ = k := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_
  change SSet.yonedaEquiv (SSet.yonedaEquiv.symm x ≫ k) = k.app n x
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- The module of an object has the value of the object pushed along the identities. -/
theorem insertion_forget :
    insertion push sec Φ hproj hnull hinert hsec ≫ (commutativeModulesOver q _).ι ≫ forget q =
      Subcomplex.lift (lift (𝟙 K) (k ≫ semiInertArrows.diagonal)) (by
        rintro Δ _ ⟨x, rfl⟩
        exact (congrArg (fun φ => φ.app Δ x) (Category.comp_id k)).symm) ≫ push ≫ Φ := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine congrArg (fun z => Φ.app n (push.app n z)) (Subtype.ext (Prod.ext ?_ ?_))
  · change (SSet.yonedaEquiv.symm x).app n ((stdSimplex.objEquiv (n := n.unop)).symm (𝟙 _)) = x
    exact SSet.yonedaEquiv.apply_symm_apply x
  · change semiInertArrows.diagonal.app n (SSet.yonedaEquiv (SSet.yonedaEquiv.symm x ≫ k)) =
      semiInertArrows.diagonal.app n (k.app n x)
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- When the pushes of the section are the section, its modules are the algebra in the modules
over itself. -/
theorem section_comp_insertion (hk : sec ≫ k = 𝟙 NFin.{u})
    (hpush : matchedPairs.map sec k semiInertArrows.source ≫ push =
      (matchedPairs (sec ≫ k) semiInertArrows.source).ι ≫ snd _ _ ≫ semiInertArrows.target ≫
        sec) :
    sec ≫ insertion push sec Φ hproj hnull hinert hsec =
      regularAlgebra q (algebraOfOperadMap hsec) := by
  rw [← cancel_mono (commutativeModulesOver q _).ι]
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun a => ?_
  have e : SSet.yonedaEquiv.symm (sec.app n a) = SSet.yonedaEquiv.symm a ≫ sec :=
    SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply])
  refine CommutativeModuleSimplex.ext ?_ rfl fun Δ p p' h => ?_
  · change SSet.yonedaEquiv.symm (sec.app n a) ≫ k = SSet.yonedaEquiv.symm a
    rw [e, Category.assoc, hk, Category.comp_id]
  · obtain ⟨⟨θ, s⟩, hp⟩ := p'
    obtain ⟨p, _⟩ := p
    obtain rfl : p = (θ, s) := h
    refine Eq.trans ?_
      (congrArg (fun φ => φ.app Δ (semiInertArrows.target.app Δ s))
        (algebraSection_algebraOfOperadMap hsec)).symm
    refine congrArg (Φ.app Δ) ?_
    have hb : ((SSet.yonedaEquiv.symm a).app Δ θ, s) ∈
        (matchedPairs (sec ≫ k) semiInertArrows.source).obj Δ :=
      (congrArg (fun φ : NFin.{u} ⟶ NFin.{u} => φ.app Δ ((SSet.yonedaEquiv.symm a).app Δ θ))
        hk).trans hp
    have h₁ := congrArg (fun φ : (matchedPairs (sec ≫ k) semiInertArrows.source : SSet.{u}) ⟶ K =>
      φ.app Δ ⟨_, hb⟩) hpush
    refine Eq.trans ?_ h₁
    exact congrArg (push.app Δ)
      (Subtype.ext (Prod.ext (congrArg (fun φ => φ.app Δ θ) e) rfl))

end commutativeModules

end InfinityCat
