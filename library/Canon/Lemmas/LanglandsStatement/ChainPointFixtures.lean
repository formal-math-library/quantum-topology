import Canon.LanglandsStatement.SatakeFunctor.ChainPoint

/-!
# Chains of trivial bundles, for tests

Trivial bundles with their maps, the chain of trivial bundles over an allowed tuple, and the
convolution of two inputs with one label each.
-/

noncomputable section

namespace LanglandsStatement.ChainPoint.Sanity

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  ClassicalLanglands InfinityCat

open scoped MonObj

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} {R : CommAlgCat.{u} k}
  [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- A restriction that keeps the algebra, between the same disc, changes no base. -/
theorem functionsTestHom_eq_id {D : PuncturedDiscData X} (f : D ⟶ D) (h : f.map = 𝟙 _) :
    functionsTestHom X f = 𝟙 _ := by
  rw [show f = 𝟙 D from PuncturedDiscData.Hom.ext h, functionsTestHom, CategoryTheory.Functor.map_id,
    PuncturedDiscData.testHom_id]

variable [Flat G.hom] [LocallyOfFinitePresentation G.hom]

/-- The map of trivial bundles over a map of bases. -/
def trivialMap {Y Y' : Over (Spec (CommRingCat.of k))} (f : Y' ⟶ Y) :
    SchemeTorsor.MapOver f (SchemeTorsor.trivial G Y') (SchemeTorsor.trivial G Y) where
  hom := lift (fst Y' G ≫ f) (snd Y' G)
  isPullback := isPullback_map_fst f G
  act_hom := by
    change lift (fst (Y' ⊗ G) G ≫ fst Y' G) ((fst (Y' ⊗ G) G ≫ snd Y' G) * snd (Y' ⊗ G) G) ≫
        lift (fst Y' G ≫ f) (snd Y' G) =
      lift (fst (Y' ⊗ G) G ≫ lift (fst Y' G ≫ f) (snd Y' G)) (snd (Y' ⊗ G) G) ≫
        lift (fst (Y ⊗ G) G ≫ fst Y G) ((fst (Y ⊗ G) G ≫ snd Y G) * snd (Y ⊗ G) G)
    apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul]

/-- Trivial maps over equal bases are the identity. -/
theorem trivialMap_self {Y : Over (Spec (CommRingCat.of k))} {f : Y ⟶ Y} (e : f = 𝟙 Y) :
    (trivialMap (G := G) f).hom = 𝟙 _ := by
  subst e
  exact (congrArg (fun z => lift z (snd Y G)) (Category.comp_id _)).trans lift_fst_snd

/-- Trivial maps compose. -/
theorem trivialMap_comp {Y Y' Y'' : Over (Spec (CommRingCat.of k))} {g : Y'' ⟶ Y'} {f : Y' ⟶ Y}
    {h : Y'' ⟶ Y} (e : g ≫ f = h) :
    (trivialMap (G := G) g).hom ≫ (trivialMap f).hom = (trivialMap h).hom := by
  subst e
  change lift (fst Y'' G ≫ g) (snd Y'' G) ≫ lift (fst Y' G ≫ f) (snd Y' G) =
    lift (fst Y'' G ≫ g ≫ f) (snd Y'' G)
  apply CartesianMonoidalCategory.hom_ext <;> simp

/-- A commutative square of bases gives one of trivial bundles. -/
theorem trivialMap_square {Y₀ Y₁ Y₁' Y₂ : Over (Spec (CommRingCat.of k))} {a : Y₂ ⟶ Y₁}
    {b : Y₁ ⟶ Y₀} {c : Y₂ ⟶ Y₁'} {d : Y₁' ⟶ Y₀} (e : a ≫ b = c ≫ d) :
    (trivialMap (G := G) a).hom ≫ (trivialMap b).hom = (trivialMap c).hom ≫ (trivialMap d).hom :=
  (trivialMap_comp e).trans (trivialMap_comp rfl).symm

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- Restrictions of discs that commute on algebras commute. -/
theorem functionsTestHom_square {D₀ D₁ D₁' D₂ : PuncturedDiscData X} (b : D₀ ⟶ D₁) (a : D₁ ⟶ D₂)
    (d : D₀ ⟶ D₁') (c : D₁' ⟶ D₂) (e : b.map ≫ a.map = d.map ≫ c.map) :
    functionsTestHom X a ≫ functionsTestHom X b = functionsTestHom X c ≫ functionsTestHom X d :=
  (functionsTestHom_comp b a (d ≫ c) e).trans (functionsTestHom_comp d c (d ≫ c) rfl).symm

/-- Trivial bundles at all nodes over any allowed tuple form a point. -/
def trivialPoint (ρ : FactorisationOperation.{w})
    (x : FactorisationOperation.Label ρ → (testScheme R ⟶ X)) (hx : IsClusterDisjoint X (FactorisationOperation.colour ρ) x) :
    ChainPoint.{u, w} X G where
  operation := ρ
  algebra := R
  points := x
  disjoint := hx
  torsor _ := SchemeTorsor.trivial G _
  restrict h := trivialMap (functionsTestHom X (ChainNode.discHom hx h))
  restrict_refl _ := trivialMap_self (functionsTestHom_eq_id _ rfl)
  restrict_trans h h' := trivialMap_comp (functionsTestHom_comp (ChainNode.discHom hx h)
    (ChainNode.discHom hx h') (ChainNode.discHom hx (h.trans h')) (Category.id_comp _))

/-- Two inputs with one label each and their convolution. -/
def pairConv : FactorisationOperation.{w} where
  src := ⟨FinPtd.of 2, fun _ => .whole 0 true⟩
  tgt := ⟨FinPtd.of 1, fun _ => .whole 1 true⟩
  root := (0 : Fin 1)
  hom :=
    { index := fun _ => some (0 : Fin 1)
      label := fun a _ _ _ => a
      reflects := fun _ _ _ _ _ _ => trivial
      isHecke_eq_false := fun _ _ _ h => nomatch h
      exists_eq_label := fun b _ j =>
        ⟨j, congrArg some (Subsingleton.elim (0 : Fin 1) b), (0 : Fin 1), rfl, rfl⟩
      before := fun _ _ a a' => a.val < a'.val
      before_congr := fun _ _ _ _ => rfl
      meets_of_before := fun b j a a' _ =>
        ⟨⟨rfl, congrArg some (Subsingleton.elim (0 : Fin 1) b), (0 : Fin 1), trivial⟩,
          rfl, congrArg some (Subsingleton.elim (0 : Fin 1) b), (0 : Fin 1), trivial⟩
      acyclic := fun a h => by
        have : ∀ x y, Relation.TransGen
            (fun a a' => ∃ (_ : Fin 1) (_ : Fin 2), a.val < a'.val) x y →
              (x : Fin 2).val < (y : Fin 2).val := by
          intro x y h
          induction h with
          | single h => obtain ⟨_, _, h⟩ := h; exact h
          | tail _ h ih => obtain ⟨_, _, h⟩ := h; exact ih.trans h
        exact lt_irrefl _ (this a a h)
      before_trans := fun _ _ _ _ _ h h' => lt_trans h h'
      before_total := fun _ _ a a' _ _ h => lt_or_gt_of_ne fun e => h (Fin.ext e) }

end LanglandsStatement.ChainPoint.Sanity

end
