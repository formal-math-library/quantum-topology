import Canon.InfinityCat.NDelta
import Canon.Lemmas.InfinityCat.Proofs.BipointedCofinal
import Canon.Lemmas.InfinityCat.Proofs.CutsCriterion

/-!
# Diagrams of cuts of ordinals over an ordinal are cofinal

Let `w` be a simplicial object of a category such that every object `a` has an ordinal `⦋k⦌` and a
finite set `P` with the arrows from `a` to the value at `⦋m⦌` the pairs of a map `⦋m⦌ ⟶ ⦋k⦌` and a
map from `P` to the cuts of `⦋m⦌`.  Adding a greatest element, which goes to the greatest element
of `⦋k⦌`, contracts the structured arrows, so `w` is cofinal.  In this form the bar construction
over an algebra is cofinal among its words with further letters (compare Lurie, *Higher algebra*,
proof of Theorem 4.5.2.1).

## Main results

* `InfinityCat.isCofinal_nerveMap_of_cutsUnder`
-/

universe u

open CategoryTheory Simplicial Opposite Limits

namespace InfinityCat

namespace BipointedFin

/-- The cuts of an ordinal, with the ordinal. -/
abbrev cutsWith : SimplexCategoryᵒᵖ ⥤ BipointedFin × SimplexCategoryᵒᵖ :=
  cuts.prod' (𝟭 _)

variable {S : BipointedFin} {k : SimplexCategory}

/-- The number of elements of the ordinal, less one. -/
abbrev size (A : StructuredArrow (S, op k) cutsWith) : ℕ :=
  A.right.unop.len

/-- The cuts of a structured arrow. -/
abbrev cutsOf (A : StructuredArrow (S, op k) cutsWith) : StructuredArrow S cuts :=
  StructuredArrow.mk (Y := A.right) A.hom.1

/-- The map of ordinals of a structured arrow. -/
abbrev mapOf (A : StructuredArrow (S, op k) cutsWith) : Fin (size A + 1) →o Fin (k.len + 1) :=
  A.hom.2.unop.toOrderHom

/-- A monotone map that respects the cuts and the maps of ordinals. -/
def withHom {A B : StructuredArrow (S, op k) cutsWith} (f : Fin (size B + 1) →o Fin (size A + 1))
    (h : ∀ s, SimplexCategory.II.map' f (A.hom.1.toFun s) = B.hom.1.toFun s)
    (h' : ∀ i, mapOf A (f i) = mapOf B i) : A ⟶ B :=
  StructuredArrow.homMk (Quiver.Hom.op (SimplexCategory.Hom.mk f : B.right.unop ⟶ A.right.unop))
    (Prod.ext (hom_ext (funext h)) (Quiver.Hom.unop_inj
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h')))))

/-- Maps of structured arrows are determined by the maps of ordinals. -/
theorem with_ext {A B : StructuredArrow (S, op k) cutsWith} {f g : A ⟶ B}
    (h : ∀ i, f.right.unop.toOrderHom i = g.right.unop.toOrderHom i) : f = g :=
  StructuredArrow.ext _ _
    (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h))))

/-- A map of structured arrows respects the cuts. -/
theorem with_toFun {A B : StructuredArrow (S, op k) cutsWith} (f : A ⟶ B) (s : Fin (S.card + 2)) :
    SimplexCategory.II.map' f.right.unop.toOrderHom (A.hom.1.toFun s) = B.hom.1.toFun s :=
  congrFun (congrArg (fun φ ↦ Hom.toFun φ.1) (StructuredArrow.w f)) s

/-- A map of structured arrows respects the maps of ordinals. -/
theorem with_mapOf {A B : StructuredArrow (S, op k) cutsWith} (f : A ⟶ B) (i) :
    mapOf A (f.right.unop.toOrderHom i) = mapOf B i :=
  congrArg (fun φ ↦ φ.2.unop.toOrderHom i) (StructuredArrow.w f)

/-- Extension of a map of ordinals by a new greatest element that goes to the greatest one. -/
def sendTop {m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) : Fin (m + 2) →o Fin (n + 1) where
  toFun := Fin.lastCases (Fin.last _) f
  monotone' a b h := by
    induction b using Fin.lastCases with
    | last => simp [Fin.le_last]
    | cast b =>
      induction a using Fin.lastCases with
      | last => exact absurd (Fin.last_le_iff.1 h) b.castSucc_ne_last
      | cast a => simpa using f.monotone (Fin.castSucc_le_castSucc_iff.1 h)

/-- On the old elements it is the map. -/
@[simp]
theorem sendTop_castSucc {m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) (i : Fin (m + 1)) :
    sendTop f i.castSucc = f i :=
  Fin.lastCases_castSucc (motive := fun _ ↦ Fin (n + 1)) (last := Fin.last n) (cast := f) i

/-- The new greatest element goes to the greatest one. -/
@[simp]
theorem sendTop_last {m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) :
    sendTop f (Fin.last _) = Fin.last _ :=
  Fin.lastCases_last (motive := fun _ ↦ Fin (n + 1)) (last := Fin.last n) (cast := f)

/-- The structured arrow with one more greatest element. -/
def withTop (A : StructuredArrow (S, op k) cutsWith) : StructuredArrow (S, op k) cutsWith :=
  StructuredArrow.mk (Y := op ⦋size A + 1⦌)
    ((topArrow (cutsOf A)).hom,
      Quiver.Hom.op (SimplexCategory.Hom.mk (sendTop (mapOf A)) : ⦋size A + 1⦌ ⟶ k))

/-- Adding a greatest element is a functor. -/
def withTopFunctor : StructuredArrow (S, op k) cutsWith ⥤ StructuredArrow (S, op k) cutsWith where
  obj := withTop
  map {A B} f := withHom (A := withTop A) (B := withTop B) (extendTop f.right.unop.toOrderHom)
    (fun s ↦ (map'_extendTop_liftCut (S := S) f.right.unop.toOrderHom s _).trans
      (congrArg (liftCut s) (with_toFun f s)))
    fun i ↦ by
      change sendTop (mapOf A) (extendTop f.right.unop.toOrderHom i) = sendTop (mapOf B) i
      induction i using Fin.lastCases with
      | last =>
        exact (congrArg (sendTop (mapOf A)) (extendTop_last _)).trans
          ((sendTop_last _).trans (sendTop_last _).symm)
      | cast i =>
        exact (congrArg (sendTop (mapOf A)) (extendTop_castSucc _ i)).trans
          ((sendTop_castSucc _ _).trans ((with_mapOf f i).trans (sendTop_castSucc _ _).symm))
  map_id A := with_ext fun i ↦ by
    induction i using Fin.lastCases with
    | last => exact extendTop_last _
    | cast i => exact extendTop_castSucc _ i
  map_comp {A B C} f g := with_ext fun i ↦ by
    induction i using Fin.lastCases with
    | last =>
      exact (extendTop_last _).trans
        ((congrArg (extendTop f.right.unop.toOrderHom) (extendTop_last _)).trans
          (extendTop_last _)).symm
    | cast i =>
      exact (extendTop_castSucc _ i).trans
        ((congrArg (extendTop f.right.unop.toOrderHom) (extendTop_castSucc _ i)).trans
          (extendTop_castSucc _ _)).symm

/-- Forgetting the greatest element. -/
def withTopToId : withTopFunctor (S := S) (k := k) ⟶ 𝟭 _ where
  app A := withHom (A := withTop A) (B := A) ⟨Fin.castSucc, Fin.strictMono_castSucc.monotone⟩
    (fun s ↦ map'_castSucc_liftCut (S := S) s _ fun h ↦ h ▸ A.hom.1.map_last)
    fun i ↦ sendTop_castSucc _ i
  naturality _ _ _ := with_ext fun i ↦ extendTop_castSucc _ i

variable (S k) in
/-- The point, sent to the greatest element, with all proper cuts empty. -/
def withPoint : StructuredArrow (S, op k) cutsWith :=
  StructuredArrow.mk (Y := op ⦋0⦌) ((pointArrow S).hom,
    Quiver.Hom.op (SimplexCategory.Hom.mk (OrderHom.const (Fin 1) (Fin.last k.len)) : ⦋0⦌ ⟶ k))

/-- The greatest element, as a map to the point. -/
def withTopToPoint : withTopFunctor (S := S) (k := k) ⟶ (Functor.const _).obj (withPoint S k) where
  app A := withHom (A := withTop A) (B := withPoint S k) (OrderHom.const (Fin 1) (Fin.last _))
    (fun s ↦ map'_last_liftCut s _) fun _ ↦ sendTop_last _
  naturality _ _ _ := with_ext fun _ ↦ extendTop_last _

/-- The categories of structured arrows have weakly contractible nerves. -/
theorem isWeakEquivalence_nerve_structuredArrow_cutsWith (S : BipointedFin) (k : SimplexCategory) :
    Canon.IsWeakEquivalence (terminal.from (nerve (StructuredArrow (S, op k) cutsWith))) :=
  Canon.isWeakEquivalence_terminalFrom_nerve_of_natTrans withTopFunctor (withPoint S k)
    withTopToId withTopToPoint

end BipointedFin

variable {K : Type u} [Category.{0} K]

/-- **A diagram whose structured arrows are maps of ordinals with maps of a finite set to cuts is
cofinal.** -/
theorem isCofinal_nerveMap_of_cutsUnder [Small.{0} K] (w : (DeltaN.{u} 1)ᵒᵖ ⥤ K)
    (h : ∀ a : K, ∃ (k : SimplexCategory) (P : Type) (_ : Finite P)
      (e : ∀ X : (DeltaN.{u} 1)ᵒᵖ, (a ⟶ w.obj X) ≃
        (X.unop.shape 0 ⟶ k) × (P → Fin ((X.unop.shape 0).len + 2))),
      ∀ {X Y : (DeltaN.{u} 1)ᵒᵖ} (f : X ⟶ Y) (g : a ⟶ w.obj X),
        e Y (g ≫ w.map f) = (f.unop 0 ≫ (e X g).1,
          fun p ↦ SimplexCategory.II.map' (f.unop 0).toOrderHom ((e X g).2 p))) :
    IsCofinal (nerveMap w) := by
  let F : (DeltaN.{u} 1)ᵒᵖ ⥤ SimplexCategoryᵒᵖ :=
    { obj := fun X ↦ op (X.unop.shape 0), map := fun f ↦ (f.unop 0).op }
  let G : SimplexCategoryᵒᵖ ⥤ (DeltaN.{u} 1)ᵒᵖ :=
    { obj := fun a ↦ op (DeltaN.of fun _ ↦ a.unop)
      map := fun f ↦ (show DeltaN.of (fun _ ↦ _) ⟶ DeltaN.of (fun _ ↦ _) from
        fun _ ↦ f.unop).op }
  have hobj : ∀ X : (DeltaN.{u} 1)ᵒᵖ, G.obj (F.obj X) = X := fun X ↦
    unop_injective (ULift.ext _ _ (funext fun i ↦ by obtain rfl := Subsingleton.elim i 0; rfl))
  have hFG : F ⋙ G = 𝟭 _ := by
    refine CategoryTheory.Functor.hext hobj fun X Y f ↦ ?_
    obtain ⟨a, rfl⟩ : ∃ a, X = G.obj a := ⟨F.obj X, (hobj X).symm⟩
    obtain ⟨c, rfl⟩ : ∃ c, Y = G.obj c := ⟨F.obj Y, (hobj Y).symm⟩
    refine heq_of_eq (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
    obtain rfl := Subsingleton.elim i 0
    rfl
  have key : w = F ⋙ G ⋙ w := by rw [← Functor.assoc, hFG, Functor.id_comp]
  rw [key]
  refine isCofinal_nerveMap_of_structuredArrow F G hFG rfl (G ⋙ w) fun a ↦ ?_
  obtain ⟨k, P, hP, e, he⟩ := h a
  obtain ⟨n, ⟨eP⟩⟩ := Finite.exists_equiv_fin P
  let Φ : StructuredArrow a (G ⋙ w) ⥤
      StructuredArrow ((⟨n⟩, op k) : BipointedFin × SimplexCategoryᵒᵖ) BipointedFin.cutsWith :=
    { obj := fun s ↦ StructuredArrow.mk (Y := s.right)
        ((BipointedFin.extendMarked eP (e (G.obj s.right) s.hom).2 :
          (⟨n⟩ : BipointedFin) ⟶ BipointedFin.cuts.obj s.right), (e (G.obj s.right) s.hom).1.op)
      map := fun {s t} g ↦ StructuredArrow.homMk g.right (by
        have hg := (he (G.map g.right) s.hom).symm.trans
          (congrArg (e _) (StructuredArrow.w g))
        refine Prod.ext ?_ ?_
        · refine (BipointedFin.extendMarked_comp eP g.right.unop _).trans ?_
          exact congrArg (fun z ↦ BipointedFin.extendMarked eP z.2) hg
        · exact congrArg (fun z ↦ Quiver.Hom.op z.1) hg) }
  have : Φ.Faithful :=
    ⟨fun {s t} g g' hg ↦ StructuredArrow.ext _ _ ((congrArg (fun φ ↦ φ.right) hg :))⟩
  have : Φ.Full := ⟨fun {s t} g ↦ ⟨StructuredArrow.homMk g.right ((e _).injective
    ((he (G.map g.right) s.hom).trans (Prod.ext
      (congrArg (fun φ ↦ φ.2.unop) (StructuredArrow.w g))
      ((BipointedFin.extendMarked_bijective eP).1
        ((BipointedFin.extendMarked_comp eP _ _).symm.trans
          (congrArg (fun φ ↦ φ.1) (StructuredArrow.w g))))))), StructuredArrow.ext _ _ rfl⟩⟩
  have : Φ.EssSurj := ⟨fun t ↦ by
    obtain ⟨c, hc⟩ := (BipointedFin.extendMarked_bijective (k := t.right.unop.len) eP).2 t.hom.1
    let g : a ⟶ (G ⋙ w).obj t.right := (e (G.obj t.right)).symm (t.hom.2.unop, fun p ↦ c p)
    refine ⟨StructuredArrow.mk (Y := t.right) g, ⟨?_⟩⟩
    have hg : e (G.obj t.right) g = (t.hom.2.unop, fun p ↦ c p) := Equiv.apply_symm_apply _ _
    refine StructuredArrow.isoMk (Iso.refl _) (Prod.ext ?_ ?_)
    · refine (congrArg (_ ≫ ·) (BipointedFin.cuts.map_id t.right)).trans
        ((Category.comp_id _).trans ?_)
      exact (congrArg (fun z ↦ BipointedFin.extendMarked eP z.2) hg).trans hc
    · exact (Category.comp_id _).trans (Quiver.Hom.unop_inj (congrArg Prod.fst hg))⟩
  have : Φ.IsEquivalence := {}
  exact Canon.isWeakEquivalence_terminalFrom_nerve_of_isEquivalence Φ
    (BipointedFin.isWeakEquivalence_nerve_structuredArrow_cutsWith _ _)

end InfinityCat
