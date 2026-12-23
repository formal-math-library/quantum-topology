/-
Morita contexts with one common object glue up to homotopy.
-/
import Canon.CobordismSingularities.Proofs.Assembly.Pullbacks
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Completion
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Proofs.Sharp
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.TransportEquivalence
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.Zigzag
import Canon.Lemmas.FurtherProofs.SimplicialSpaces.HomotopyGluing
import Canon.Lemmas.FurtherProofs.SimplicialSpaces.Proofs.SharpPullback

/-!
# Gluing of Morita contexts

A Morita context is the same, up to homotopy, as its corner at one object with an algebroid for each
other object. So Morita contexts with one common object glue up to homotopy.

## Main results

* `gluesUpToHomotopy_bimoduleNerve`
-/

universe u

open CategoryTheory Limits HigherFusion HigherCat

namespace FurtherProofs.MultifusionClassification

variable {k : Type u} [Field k] {I : Type*} [Category* I]

/-- A functor to realised algebroids over a functor to complete contexts. -/
structure AlgebroidsOver (b : I ⥤ (isComplete (k := k)).FullSubcategory) where
  /-- The algebroids. -/
  algebroid (i : I) : RealizedAlgebroid (b.obj i).obj
  /-- The maps of the elements. -/
  index {i j : I} (f : i ⟶ j) : (algebroid i).index → (algebroid j).index
  /-- They respect the algebroids. -/
  map_eq {i j : I} (f : i ⟶ j) : (algebroid i).toAlgebroid.map (b.map f).hom.1.functor =
    (algebroid j).toAlgebroid.restrict (index f)
  /-- Identities. -/
  index_id (i : I) : index (𝟙 i) = id
  /-- Composites. -/
  index_comp {i j l : I} (f : i ⟶ j) (g : j ⟶ l) : index (f ≫ g) = index g ∘ index f

namespace AlgebroidsOver

variable {J : Type}

/-- Families of algebroids over a functor to complete contexts. -/
def toFunctor {b : I ⥤ (isComplete (k := k)).FullSubcategory} (A : J → AlgebroidsOver b) :
    I ⥤ CompleteAlgebroids k J where
  obj i := ⟨⟨(b.obj i).obj, fun j => (A j).algebroid i⟩, (b.obj i).property⟩
  map f := ⟨(b.map f).hom, fun j => (A j).index f, fun j => (A j).map_eq f⟩
  map_id i := InducedCategory.Hom.ext (CornerAlgebroids.Hom.ext
    (congrArg (fun f : b.obj i ⟶ _ => f.hom) (b.map_id i)) (funext fun j => (A j).index_id i))
  map_comp f g := InducedCategory.Hom.ext (CornerAlgebroids.Hom.ext
    (congrArg (fun f : b.obj _ ⟶ b.obj _ => f.hom) (b.map_comp f g))
    (funext fun j => (A j).index_comp f g))

/-- The members of a functor to families of algebroids. -/
def ofFunctor (x : I ⥤ CompleteAlgebroids k J) (j : J) :
    AlgebroidsOver (x ⋙ forgetComplete k J) where
  algebroid i := (x.obj i).obj.algebroid j
  index f := (x.map f).hom.index j
  map_eq f := (x.map f).hom.map_eq j
  index_id i := congrArg (fun f => f.hom.index j) (x.map_id i)
  index_comp f g := congrArg (fun f => f.hom.index j) (x.map_comp f g)

theorem toFunctor_ofFunctor (x : I ⥤ CompleteAlgebroids k J) : toFunctor (ofFunctor x) = x := rfl

/-- Families of algebroids with one more member. -/
def glue (x : I ⥤ CompleteAlgebroids k J) (y : I ⥤ CompleteAlgebroids k Unit)
    (h : y ⋙ forgetComplete k Unit = x ⋙ forgetComplete k J) :
    I ⥤ CompleteAlgebroids k (Option J) :=
  toFunctor fun o => o.elim (h ▸ ofFunctor y ()) (ofFunctor x)

end AlgebroidsOver

variable (k) in
/-- Restriction of families of algebroids in complete contexts. -/
def reindexComplete {J J' : Type} (f : J → J') : CompleteAlgebroids k J' ⥤ CompleteAlgebroids k J :=
  (isComplete.inverseImage (CornerAlgebroids.forget k J)).lift
    (ObjectProperty.ι _ ⋙ CornerAlgebroids.reindex f) fun X => X.property

namespace AlgebroidsOver

variable {J : Type}

theorem glue_congr {x x' : I ⥤ CompleteAlgebroids k J} {y y' : I ⥤ CompleteAlgebroids k Unit}
    (hx : x = x') (hy : y = y') (h : y ⋙ forgetComplete k Unit = x ⋙ forgetComplete k J)
    (h' : y' ⋙ forgetComplete k Unit = x' ⋙ forgetComplete k J) : glue x y h = glue x' y' h' := by
  subst hx hy
  rfl

theorem glue_some (x : I ⥤ CompleteAlgebroids k J) (y : I ⥤ CompleteAlgebroids k Unit)
    (h : y ⋙ forgetComplete k Unit = x ⋙ forgetComplete k J) :
    glue x y h ⋙ reindexComplete k some = x := rfl

theorem glue_none (x : I ⥤ CompleteAlgebroids k J) (y : I ⥤ CompleteAlgebroids k Unit)
    (h : y ⋙ forgetComplete k Unit = x ⋙ forgetComplete k J) :
    glue x y h ⋙ reindexComplete k (fun _ => none) = y := by
  have key : ∀ {b b' : I ⥤ (isComplete (k := k)).FullSubcategory} (h : b = b')
      (A : AlgebroidsOver b), toFunctor (fun _ : Unit => (h ▸ A : AlgebroidsOver b')) =
        toFunctor fun _ : Unit => A := by
    rintro b _ rfl A
    rfl
  exact key h (ofFunctor y ())

theorem glue_reindex (z : I ⥤ CompleteAlgebroids k (Option J)) :
    glue (z ⋙ reindexComplete k some) (z ⋙ reindexComplete k fun _ => none) rfl = z := by
  refine (congrArg toFunctor ?_).trans (toFunctor_ofFunctor z)
  funext o
  cases o <;> rfl

end AlgebroidsOver

/-- Families of algebroids with one more member form a fibre product. -/
theorem isPullback_reindexComplete (J : Type) :
    IsPullback (nerveMap (reindexComplete k fun _ : Unit => (none : Option J)))
      (nerveMap (reindexComplete k (some : J → Option J)))
      (nerveMap (forgetComplete k Unit)) (nerveMap (forgetComplete k J)) := by
  refine IsPullback.of_forall_isPullback_app fun m => ?_
  rw [Types.isPullback_iff]
  refine ⟨rfl, fun z z' h => (AlgebroidsOver.glue_reindex z).symm.trans
    (Eq.trans ?_ (AlgebroidsOver.glue_reindex z')), fun y x h =>
    ⟨AlgebroidsOver.glue x y h, AlgebroidsOver.glue_none x y h, AlgebroidsOver.glue_some x y h⟩⟩
  exact AlgebroidsOver.glue_congr h.2 h.1 rfl rfl

/-! ### Renumbering -/

/-- Renumbering of the objects is an equivalence of nerves. -/
theorem isWeakEquivalence_reindex {m n : ℕ} (σ : Fin (m + 1) ≃ Fin (n + 1)) :
    IsWeakEquivalence (nerveMap (BimoduleContext.reindex (k := k) σ)) := by
  have h {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (g : Fin (n + 1) → Fin (m + 1))
      (hf : g ∘ f = id) : Zigzag (BimoduleContext.reindex g ⋙ BimoduleContext.reindex f)
        (𝟭 (BimoduleContext k m)) := by
    rw [← BimoduleContext.reindex_comp, hf, BimoduleContext.reindex_id]
  exact isWeakEquivalence_nerveMap_of_zigzag _ (BimoduleContext.reindex σ.symm)
    (h σ.symm σ σ.self_comp_symm) (h σ σ.symm σ.symm_comp_self)

/-- Renumbering of algebroids is an equivalence of nerves. -/
theorem isWeakEquivalence_cornerAlgebroidsReindex {J J' : Type} (e : J ≃ J') :
    IsWeakEquivalence (nerveMap (CornerAlgebroids.reindex (k := k) e)) := by
  have h : ∀ {J : Type} (f : J → J), f = id →
      Zigzag (CornerAlgebroids.reindex (k := k) f) (𝟭 (CornerAlgebroids k J)) := by
    rintro J _ rfl
    exact show Zigzag (𝟭 (CornerAlgebroids k J)) (𝟭 _) from .refl _
  exact isWeakEquivalence_nerveMap_of_zigzag _ (CornerAlgebroids.reindex e.symm)
    (h (e ∘ e.symm) e.self_comp_symm) (h (e.symm ∘ e) e.symm_comp_self)

/-- The algebroids of the frames of all objects over one of them. -/
theorem isWeakEquivalence_toAlgebroids_of_bijective {n : ℕ}
    (hn : IsWeakEquivalence (nerveMap (toAlgebroids (k := k) (n := n) Fin.succ 0))) {J : Type}
    (a : J → Fin (n + 1)) (i : Fin (n + 1))
    (h : Function.Bijective fun o : Option J => o.elim i a) :
    IsWeakEquivalence (nerveMap (toAlgebroids (k := k) a i)) := by
  let e : J ≃ Fin n := ((Equiv.ofBijective _ h).trans (finSuccEquiv n)).removeNone
  let σ : Fin (n + 1) ≃ Fin (n + 1) := (finSuccEquiv n).trans
    ((Equiv.optionCongr e.symm).trans (Equiv.ofBijective _ h))
  have he : BimoduleContext.reindex (k := k) σ ⋙ toAlgebroids Fin.succ 0 ⋙
      CornerAlgebroids.reindex e = toAlgebroids (fun j => σ (e j).succ) (σ 0) :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl
  have key : IsWeakEquivalence (nerveMap (toAlgebroids (k := k) (fun j => σ (e j).succ) (σ 0))) :=
    he ▸ (isWeakEquivalence_reindex σ).comp (hn.comp (isWeakEquivalence_cornerAlgebroidsReindex e))
  have ha : (fun j => σ (e j).succ) = a := funext fun j => by
    change ((finSuccEquiv n (e j).succ).map e.symm).elim i a = a j
    simp
  have hi : σ 0 = i := by
    change ((finSuccEquiv n 0).map e.symm).elim i a = i
    simp
  rwa [ha, hi] at key

/-- One more value of an injective map. -/
theorem injective_elim {α β : Type} {f : α → β} {b : β} (hf : Function.Injective f)
    (hb : ∀ a, f a ≠ b) : Function.Injective fun o : Option α => o.elim b f := by
  rintro (_ | x) (_ | y) h
  · rfl
  · exact absurd h.symm (hb y)
  · exact absurd h (hb x)
  · exact congrArg some (hf h)

/-! ### Completion -/

variable [IsAlgClosed k] [CharZero k]

/-- Completion is an equivalence of nerves. -/
theorem isWeakEquivalence_isComplete_ι :
    IsWeakEquivalence (nerveMap (isComplete (k := k)).ι) := by
  obtain ⟨Q, η, hQ⟩ := exists_completion (k := k)
  refine isWeakEquivalence_nerveMap_of_zigzag _ (isComplete.lift Q hQ) (.single (.inr ⟨?_⟩))
    (.single (.inr ⟨η⟩))
  exact
    { app := fun X => ObjectProperty.homMk (η.app X.obj)
      naturality := fun X Y f => InducedCategory.Hom.ext (η.naturality f.hom) }

variable (k) in
/-- Completion of the contexts below is an equivalence of nerves of families of algebroids. -/
theorem isWeakEquivalence_completeAlgebroids (J : Type) :
    IsWeakEquivalence (nerveMap (ObjectProperty.ι
      (isComplete.inverseImage (CornerAlgebroids.forget k J)))) := by
  obtain ⟨Q, η, hQ⟩ := exists_completion (k := k)
  let F : CornerAlgebroids k J ⥤ CornerAlgebroids k J :=
    { obj := fun X => ⟨Q.obj X.corner, fun j => (RealizedAlgebroid.transport (η.app X.corner)).obj
        (X.algebroid j)⟩
      map := fun {X Y} f => ⟨Q.map f.corner, f.index, fun j =>
        (congrArg (fun θ => (X.algebroid j).toAlgebroid.map θ.1.functor)
          (η.naturality f.corner)).symm.trans
            (congrArg (Algebroid.map (η.app Y.corner).1.functor) (f.map_eq j))⟩
      map_id := fun X => CornerAlgebroids.Hom.ext (Q.map_id X.corner) rfl
      map_comp := fun f g => CornerAlgebroids.Hom.ext (Q.map_comp f.corner g.corner) rfl }
  let t : 𝟭 _ ⟶ F :=
    { app := fun X => ⟨η.app X.corner, fun _ => id, fun _ => rfl⟩
      naturality := fun X Y f => CornerAlgebroids.Hom.ext (η.naturality f.corner) rfl }
  refine isWeakEquivalence_nerveMap_of_zigzag _
    ((isComplete.inverseImage (CornerAlgebroids.forget k J)).lift F fun X => hQ _)
    (.single (.inr ⟨?_⟩)) (.single (.inr ⟨t⟩))
  exact
    { app := fun X => ObjectProperty.homMk (t.app X.obj)
      naturality := fun X Y f => InducedCategory.Hom.ext (t.naturality f.hom) }

/-- Algebroids in a common context glue up to homotopy. -/
theorem isHomotopyPullback_cornerAlgebroids (J : Type) :
    IsHomotopyPullback (nerveMap (CornerAlgebroids.reindex (k := k) (some : J → Option J)))
      (nerveMap (CornerAlgebroids.reindex fun _ : Unit => (none : Option J)))
      (nerveMap (CornerAlgebroids.forget k J)) (nerveMap (CornerAlgebroids.forget k Unit)) :=
  (CobordismSingularities.Pullback.isHomotopyPullback_flip_iff _ _ _ _).1
    ((isHomotopyPullback_iff_of_isWeakEquivalence
      (isWeakEquivalence_completeAlgebroids k (Option J))
      (isWeakEquivalence_completeAlgebroids k Unit) (isWeakEquivalence_completeAlgebroids k J)
      isWeakEquivalence_isComplete_ι rfl rfl rfl rfl rfl rfl).1
        ((isSharp_forgetComplete isWeakEquivalence_transport).isHomotopyPullback
          (isPullback_reindexComplete J)))

/-- **Morita contexts with one common object glue up to homotopy.** -/
theorem gluesUpToHomotopy_bimoduleNerve
    (h : ∀ n, IsWeakEquivalence (nerveMap (toAlgebroids (k := k) (n := n) Fin.succ 0))) :
    FiniteSets.GluesUpToHomotopy (bimoduleNerve k) := by
  intro n i
  have h₁ := isWeakEquivalence_toAlgebroids_of_bijective (h n) i.succAbove i
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨injective_elim Fin.succAbove_right_injective i.succAbove_ne, by simp⟩)
  have h₂ := isWeakEquivalence_toAlgebroids_of_bijective (h 1) (fun _ : Unit => 1) 0
    (by decide)
  have h₃ := isWeakEquivalence_toAlgebroids_of_bijective (h (n + 1))
    (fun o : Option (Fin n) => o.elim (Fin.last (n + 1)) fun j => (i.succAbove j).castSucc)
    i.castSucc ((Fintype.bijective_iff_injective_and_card _).2 ⟨injective_elim (injective_elim
      ((Fin.castSucc_injective _).comp Fin.succAbove_right_injective)
        fun j => (Fin.castSucc_lt_last _).ne) (Option.rec (Fin.castSucc_lt_last i).ne'
          fun j h => i.succAbove_ne j (Fin.castSucc_injective _ h)), by simp⟩)
  have e₁ : BimoduleContext.reindex (k := k) Fin.castSucc ⋙ toAlgebroids i.succAbove i =
      toAlgebroids (fun o : Option (Fin n) => o.elim (Fin.last (n + 1)) fun j =>
        (i.succAbove j).castSucc) i.castSucc ⋙ CornerAlgebroids.reindex some :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl
  have e₂ : BimoduleContext.reindex (k := k) ![i.castSucc, Fin.last (n + 1)] ⋙
      toAlgebroids (fun _ : Unit => 1) 0 = toAlgebroids (fun o : Option (Fin n) =>
        o.elim (Fin.last (n + 1)) fun j => (i.succAbove j).castSucc) i.castSucc ⋙
          CornerAlgebroids.reindex fun _ => none :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl
  exact (isHomotopyPullback_iff_of_isWeakEquivalence (γ := 𝟙 (nerve (BimoduleContext k 0)))
    h₃ h₁ h₂ (isWeakEquivalence_of_isIso _) (congrArg nerveMap e₁) (congrArg nerveMap e₂) rfl rfl
      (FiniteSets.map_castSucc_comp_map_point (bimoduleNerve k) i) rfl).2
        (isHomotopyPullback_cornerAlgebroids (k := k) (Fin n))

end FurtherProofs.MultifusionClassification
