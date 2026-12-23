import Canon.LanglandsStatement.SatakeFunctor.GrassmannianPoint
import Canon.Lemmas.LanglandsStatement.GrassmannianPoint.TorsorClasses
import Canon.Lemmas.LanglandsStatement.PuncturedDiscPieces

/-!
# Factorisation of the Beilinson–Drinfeld Grassmannian on discs

If a tuple consists of finitely many points with disjoint graphs, each perhaps repeated, the disc
around the tuple is the disjoint union of the discs around these points.  So a point of the
Grassmannian over the tuple is a family of points of the Grassmannian of one point, its
restrictions.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Proposition 3.1.13.

## Main results

* `LanglandsStatement.GrassmannianPoint.existsUnique_class_of_pieces`: trivialised bundles on a
  scheme in open pieces.
* `LanglandsStatement.GrassmannianPoint.exists_equiv_parts`: the factorisation.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands
open AlgebraicGeometry.SchemeTorsor (MapOver)
open SatakeTheory.Factorisation

namespace LanglandsStatement.GrassmannianPoint

/-- **Trivialised bundles on a scheme in open pieces are families of those on the pieces.** -/
theorem existsUnique_class_of_pieces {B : Scheme.{u}} {G : Over B} [GrpObj G] {α : Type} [Finite α]
    {Y U : Over B} {V W : α → Over B} {j : ∀ a, V a ⟶ Y} {i : ∀ a, W a ⟶ U} {p : U ⟶ Y}
    {q : ∀ a, W a ⟶ V a} [Flat G.hom] [LocallyOfFinitePresentation G.hom]
    (hj : IsPieces j) (hi : IsPieces i) (w : ∀ a, i a ≫ p = q a ≫ j a)
    (b : ∀ a, TrivialisedTorsor.Class G (q a)) :
    ∃! c : TrivialisedTorsor.Class G p, ∀ a, c.pullback (j a) (i a) (w a) = b a := by
  choose E hE using fun a => TrivialisedTorsor.exists_toClass_eq (b a)
  obtain ⟨P, hP⟩ := exists_torsor_of_pieces hj fun a => (E a).torsor
  let m a := (hP a).some
  obtain ⟨t, ht⟩ := hi.exists_desc fun a => (E a).triv ≫ (m a).hom
  have htp : t ≫ P.proj = p := hi.hom_ext fun a => by
    rw [← Category.assoc, ht, Category.assoc, (m a).isPullback.w, w a, ← Category.assoc,
      (E a).triv_proj]
  refine ⟨TrivialisedTorsor.toClass ⟨P, t, htp⟩, fun a => Eq.trans (Eq.symm
    (TrivialisedTorsor.toClass_eq_pullback (w a) (m a).hom (m a).isPullback (m a).act_hom
      (ht a).symm)) (hE a), fun c' hc' => ?_⟩
  obtain ⟨⟨P', t', ht'⟩, rfl⟩ := TrivialisedTorsor.exists_toClass_eq c'
  choose n hn using fun a =>
    TrivialisedTorsor.exists_mapOver_of_eq_pullback ((hE a).trans (hc' a).symm)
  obtain ⟨f, hf⟩ := exists_mapOver_of_pieces hj m (𝟙 Y) fun a => (n a).comp (.idMap P' rfl)
  refine (TrivialisedTorsor.toClass_eq_iff.2 ⟨f.toIso rfl, hi.hom_ext fun a => ?_⟩).symm
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f.hom) (ht a)).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg ((E a).triv ≫ ·) ((hf a).trans
    (Category.comp_id _))).trans (hn a))

variable {k : Type u} [CommRing k] {X G : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  [GrpObj G] {I α : Type} [Finite I] [Finite α]
  {R : CommAlgCat.{u} k} {x : I → (testScheme R ⟶ X)} {y : α → (testScheme R ⟶ X)}
  (hr : Set.range x = Set.range y)
  (hoff : ∀ a b, a ≠ b → LiesOffGraphs (fun _ : PUnit.{1} => (y a).left) (𝟙 _) (y b).left)

include hr hoff in
/-- The disc around a tuple restricts to that around one of its points. -/
def partHom (a : α) {s : Set I} {s' : Set Unit} (h : s.Nonempty → s'.Nonempty) :
    tupleDisc x s ⟶ tupleDisc (fun _ : Unit => y a) s' where
  map := 𝟙 R
  exists_eq q hq := by
    obtain ⟨_, -, rfl⟩ := (Set.Finite.mem_toFinset _).1 hq
    obtain ⟨i, hi⟩ := hr.ge ⟨a, rfl⟩
    exact ⟨x i, by simp, by rw [PuncturedDiscData.testHom_id, Category.id_comp, hi]⟩
  mem_punctured p hp := by
    obtain ⟨i, hi, rfl⟩ := (Set.Finite.mem_toFinset _).1 hp
    obtain ⟨b, hb⟩ := hr.le ⟨i, rfl⟩
    rw [PuncturedDiscData.testHom_id, Category.id_comp, ← hb]
    by_cases hab : a = b
    · obtain ⟨j, hj⟩ := h ⟨i, hi⟩
      exact Or.inl ((Set.Finite.mem_toFinset _).2 ⟨j, hj, congrArg y hab⟩)
    · refine Or.inr fun t ⟨q, hq⟩ => ?_
      obtain ⟨_, -, rfl⟩ := (Set.Finite.mem_toFinset _).1 hq
      exact hoff a b hab t PUnit.unit

/-- The discs around the points are the pieces of the disc around the tuple. -/
theorem isPieces_partHom {s : Set I} {s' : Set Unit} (h : s.Nonempty → s'.Nonempty)
    (h' : s'.Nonempty → s = Set.univ) :
    IsPieces fun a => functionsTestHom X (partHom hr hoff a h) := by
  refine PuncturedDiscData.isPieces_functions (fun q => ?_) (fun a b hab q hq q' hq' => ?_)
    (fun a q hq => ?_) (fun a => partHom hr hoff a h) fun _ => rfl
  · simp only [Set.Finite.mem_toFinset, Set.image_univ, hr, Set.range_const, Set.mem_singleton_iff,
      Set.mem_range, eq_comm]
  · obtain ⟨_, -, rfl⟩ := (Set.Finite.mem_toFinset _).1 hq
    obtain ⟨_, -, rfl⟩ := (Set.Finite.mem_toFinset _).1 hq'
    exact hoff a b hab
  · obtain ⟨j, hj, rfl⟩ := (Set.Finite.mem_toFinset _).1 hq
    obtain ⟨i, hi⟩ := hr.ge ⟨a, rfl⟩
    exact (Set.Finite.mem_toFinset _).2 ⟨i, h' ⟨j, hj⟩ ▸ trivial, hi⟩

/-- The points of the Grassmannian over a tuple are the trivialised bundles on its disc. -/
def pointEquiv (x : I → (testScheme R ⟶ X)) : {A : GrassmannianPoint X G I R // A.points = x} ≃
    TrivialisedTorsor.Class G (tuplePuncture x) where
  toFun A := A.2 ▸ A.1.bundle
  invFun c := ⟨⟨x, c⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨_, _⟩, rfl⟩
    rfl
  right_inv _ := rfl

include hr hoff in
/-- **Factorisation.** Over a tuple whose points are those of a family with disjoint graphs, a point
of the Grassmannian is a family of points over these, its restrictions to the discs around them. -/
theorem exists_equiv_parts [Flat G.hom] [LocallyOfFinitePresentation G.hom] :
    ∃ Ψ : {A : GrassmannianPoint X G I R // A.points = x} ≃
        ∀ a, {B : GrassmannianPoint X G Unit R // B.points = fun _ => y a},
      ∀ A a, ∃ (d : tupleDisc A.1.points ∅ ⟶ tupleDisc (Ψ A a).1.points ∅)
        (d' : tupleDisc A.1.points Set.univ ⟶ tupleDisc (Ψ A a).1.points Set.univ) (w : _),
        d.map = 𝟙 R ∧ d'.map = 𝟙 R ∧ (Ψ A a).1.bundle =
          A.1.bundle.pullback (functionsTestHom X d) (functionsTestHom X d') w := by
  let d a := partHom hr hoff a (s := ∅) (s' := ∅) fun h => absurd h Set.not_nonempty_empty
  let d' a := partHom hr hoff a (s := Set.univ) (s' := Set.univ) fun _ => Set.univ_nonempty
  have hd : IsPieces fun a => functionsTestHom X (d a) :=
    isPieces_partHom hr hoff _ fun h => absurd h Set.not_nonempty_empty
  have hd' : IsPieces fun a => functionsTestHom X (d' a) := isPieces_partHom hr hoff _ fun _ => rfl
  have w a : functionsTestHom X (d' a) ≫ tuplePuncture x =
      tuplePuncture (fun _ : Unit => y a) ≫ functionsTestHom X (d a) :=
    (ChainPoint.functionsTestHom_comp _ (d' a) (partHom hr hoff a fun _ => Set.univ_nonempty)
      (Category.id_comp _)).trans
        (ChainPoint.functionsTestHom_comp (d a) _ _ (Category.comp_id _)).symm
  let Φ : TrivialisedTorsor.Class G (tuplePuncture x) ≃
      ∀ a, TrivialisedTorsor.Class G (tuplePuncture fun _ : Unit => y a) :=
    Equiv.ofBijective (fun c a => c.pullback _ _ (w a)) ((Function.bijective_iff_existsUnique _).2
      fun b => by simpa only [funext_iff] using existsUnique_class_of_pieces hd hd' w b)
  refine ⟨(pointEquiv x).trans (Φ.trans (Equiv.piCongrRight fun a => (pointEquiv _).symm)), ?_⟩
  rintro ⟨⟨_, c⟩, rfl⟩ a
  exact ⟨d a, d' a, w a, rfl, rfl, rfl⟩

end LanglandsStatement.GrassmannianPoint

end
