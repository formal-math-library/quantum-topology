/-
Edges and cells of the 2-groupoid of nondegenerate braided fusion categories over sVect.
-/
import Canon.HigherFusion.FusionTwo.Classification.NondegenerateSpace

/-!
# Edges and cells of `BMF1C^ndeg(sVect)`

* `HigherFusion.NondegenerateSimplex.edge`: the compatible braided equivalence on an edge.
* `HigherFusion.NondegenerateSimplex.changeEdges`: a simplex with its edges replaced by
  isomorphic ones.
* `HigherFusion.NondegenerateSimplex.unitIso`: the edge from a vertex to itself is the identity.
-/

universe u

open CategoryTheory Bicategory MonoidalCategory.BraidedEquivalenceGroupoid

noncomputable section

namespace CategoryTheory.Bicategory

/-- Associativity of cells is kept by isomorphisms of 1-morphisms. -/
theorem conj_assoc {B : Type*} [Bicategory B] {a b c d : B} {f f' : a ⟶ b} {g g' : b ⟶ c}
    {h h' : c ⟶ d} {fg fg' : a ⟶ c} {gh gh' : b ⟶ d} {t t' : a ⟶ d} (u : f' ≅ f) (v : g' ≅ g)
    (w : h' ≅ h) (p : fg' ≅ fg) (q : gh' ≅ gh) (r : t' ≅ t) {x : f ≫ g ⟶ fg} {y : g ≫ h ⟶ gh}
    {z : fg ≫ h ⟶ t} {z' : f ≫ gh ⟶ t}
    (e : x ▷ h ≫ z = (α_ f g h).hom ≫ f ◁ y ≫ z') :
    (u.hom ▷ g' ≫ f ◁ v.hom ≫ x ≫ p.inv) ▷ h' ≫ p.hom ▷ h' ≫ fg ◁ w.hom ≫ z ≫ r.inv =
      (α_ f' g' h').hom ≫ f' ◁ (v.hom ▷ h' ≫ g ◁ w.hom ≫ y ≫ q.inv) ≫ u.hom ▷ gh' ≫
        f ◁ q.hom ≫ z' ≫ r.inv := by
  rw [whisker_exchange_assoc u.hom]
  have h1 := whisker_exchange_assoc x w.hom (z ≫ r.inv)
  simp only [Bicategory.comp_whiskerRight, Category.assoc, Bicategory.inv_hom_whiskerRight_assoc,
    ← h1, Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_inv_hom_assoc, reassoc_of% e]
  simp

end CategoryTheory.Bicategory

namespace CategoryTheory.Functor

open MonoidalCategory Functor.LaxMonoidal

universe v

variable {C : Type u} [Category.{v} C] {H : C ⥤ C} [H.Full] [H.Faithful] (c : H ⋙ H ≅ H)

/-- A fully faithful endofunctor isomorphic to its square is isomorphic to the identity. -/
noncomputable def isoIdOfSquare : H ≅ 𝟭 C :=
  NatIso.ofComponents (fun X => H.preimageIso (c.app X)) fun {X Y} f => H.map_injective (by
    simpa using c.hom.naturality f)

@[simp]
theorem map_isoIdOfSquare_hom_app (X : C) : H.map ((isoIdOfSquare c).hom.app X) = c.hom.app X := by
  simp [isoIdOfSquare]

/-- An isomorphism with the identity is determined by the one with the square. -/
theorem eq_isoIdOfSquare (u : H ≅ 𝟭 C) (h : ∀ X, H.map (u.hom.app X) = c.hom.app X) :
    u = isoIdOfSquare c :=
  Iso.ext (NatTrans.ext (funext fun X => H.map_injective ((h X).trans
    (map_isoIdOfSquare_hom_app c X).symm)))

variable [MonoidalCategory C]

theorem isMonoidal_isoIdOfSquare [H.LaxMonoidal] [∀ X Y, IsIso (μ H X Y)] [IsIso (ε H)]
    [NatTrans.IsMonoidal c.hom] : NatTrans.IsMonoidal (isoIdOfSquare c).hom where
  unit := by
    have h := NatTrans.IsMonoidal.unit (τ := c.hom)
    apply H.map_injective
    rw [H.map_comp, map_isoIdOfSquare_hom_app, ← cancel_epi (ε H)]
    simpa using h
  tensor X Y := by
    have h := NatTrans.IsMonoidal.tensor (τ := c.hom) X Y
    apply H.map_injective
    rw [H.map_comp, map_isoIdOfSquare_hom_app, ← cancel_epi (μ H (H.obj X) (H.obj Y))]
    simp only [comp_μ, Functor.comp_obj, Category.assoc] at h
    rw [h, ← map_isoIdOfSquare_hom_app c X, ← map_isoIdOfSquare_hom_app c Y]
    exact (μ_natural H _ _).trans (congrArg (_ ≫ H.map ·) (Category.comp_id _).symm)

end CategoryTheory.Functor

namespace HigherFusion

open TensorCat SVectNondegenerate

variable {k : Type u} [Field k] {ι : Type} [Preorder ι]

namespace NondegenerateSimplex

section ChangeEdges

private theorem comp_iso_aux {E : Type*} [Category* E] {a b c d e f g h : E} {s : a ⟶ b}
    {t : b ⟶ c} {v : c ⟶ d} {i : d ⟶ e} {j : e ⟶ d} {w : d ⟶ f} {r : b ⟶ g} {m : g ⟶ h}
    {n : h ⟶ f} {q : c ⟶ h} (h₁ : i ≫ j = 𝟙 d) (h₂ : v ≫ w = q ≫ n) (h₃ : r ≫ m = t ≫ q) :
    (s ≫ t ≫ v ≫ i) ≫ j ≫ w = (s ≫ r) ≫ m ≫ n := by
  simp only [Category.assoc, reassoc_of% h₁, h₂, reassoc_of% h₃]

variable (x : NondegenerateSimplex k ι)

/-- A 1-morphism isomorphic to the edge of a simplex. -/
abbrev EdgeIso {i j : ι} (p : i ≤ j) : Type u :=
  Σ F : (x.obj i).toBraidedFusionCat ⟶ (x.obj j).toBraidedFusionCat, F ≅ x.hom p

/-- A simplex with its edges replaced by isomorphic ones. -/
def changeEdges (u : ∀ {i j : ι} (p : i ≤ j), x.EdgeIso p) : NondegenerateSimplex k ι where
  obj := x.obj
  hom p := (u p).1
  iso p := Functor.isoWhiskerLeft (x.obj _).embedding (asIso (natTrans (u p).2.hom)) ≪≫ x.iso p
  iso_isMonoidal p := by
    have := x.iso_isMonoidal p
    dsimp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom, asIso_hom]
    infer_instance
  comp p q :=
    (u p).2.hom ▷ (u q).1 ≫ x.hom p ◁ (u q).2.hom ≫ x.comp p q ≫ (u (p.trans q)).2.inv
  comp_iso {i _ _} p q e :=
    (comp_iso_aux (congrArg (fun η => (natTrans η).app ((x.obj i).embedding.obj e))
      (u (p.trans q)).2.inv_hom_id) (x.comp_iso p q e)
      ((natTrans (u q).2.hom).naturality ((x.iso p).hom.app e))).trans
        (congrArg (· ≫ _) ((functorOf (u q).1).map_comp _ _).symm)
  comp_assoc p q r := by
    simpa only [Category.assoc] using
      conj_assoc (u p).2 (u q).2 (u r).2 (u (p.trans q)).2 (u (q.trans r)).2
        (u ((p.trans q).trans r)).2 (x.comp_assoc p q r)

theorem changeEdges_refl : x.changeEdges (fun p => ⟨x.hom p, Iso.refl _⟩) = x := by
  refine ext' rfl (fun _ => HEq.rfl) (fun p => heq_of_eq ?_) fun p q => heq_of_eq ?_
  · ext e
    exact Category.id_comp _
  · dsimp only [changeEdges]
    simp
    rfl

open scoped Classical in
/-- A simplex with one edge replaced by an isomorphic one. -/
def changeEdge {a b : ι} (p : a ≤ b) (v : x.EdgeIso p) : NondegenerateSimplex k ι :=
  x.changeEdges fun {i j} q =>
    if h : i = a ∧ j = b then (by obtain ⟨rfl, rfl⟩ := h; exact v) else ⟨x.hom q, Iso.refl _⟩

variable {κ : Type} [Preorder κ]

theorem pullback_changeEdge {a b : ι} (p : a ≤ b) (v : x.EdgeIso p) (f : κ →o ι)
    (hf : ∀ i j, i ≤ j → ¬ (f i = a ∧ f j = b)) :
    (x.changeEdge p v).pullback f = x.pullback f := by
  refine Eq.trans ?_ (x.pullback f).changeEdges_refl
  change (x.pullback f).changeEdges _ = _
  congr 1
  funext i j q
  exact dif_neg (hf i j q)

theorem changeEdge_hom {a b : ι} (p : a ≤ b) (v : x.EdgeIso p) :
    (x.changeEdge p v).hom p = v.1 :=
  congrArg Sigma.fst (dif_pos (⟨rfl, rfl⟩ : a = a ∧ b = b))

theorem changeEdge_iso {a b : ι} (p : a ≤ b) (v : x.EdgeIso p) :
    HEq ((x.changeEdge p v).iso p)
      (Functor.isoWhiskerLeft (x.obj a).embedding (asIso (natTrans v.2.hom)) ≪≫ x.iso p) :=
  congr_arg_heq (fun w : x.EdgeIso p =>
    Functor.isoWhiskerLeft (x.obj a).embedding (asIso (natTrans w.2.hom)) ≪≫ x.iso p)
      (dif_pos (⟨rfl, rfl⟩ : a = a ∧ b = b))

theorem changeEdge_comp {a b c : ι} (p : a ≤ b) (q : b ≤ c) (v : x.EdgeIso (p.trans q))
    (h : a ≠ b) (h' : b ≠ c) : HEq ((x.changeEdge (p.trans q) v).comp p q)
      (x.comp p q ≫ v.2.inv) := by
  have key : ∀ (s : x.EdgeIso p) (t : x.EdgeIso q) (w : x.EdgeIso (p.trans q)),
      s = ⟨x.hom p, Iso.refl _⟩ → t = ⟨x.hom q, Iso.refl _⟩ → w = v →
      HEq (s.2.hom ▷ t.1 ≫ x.hom p ◁ t.2.hom ≫ x.comp p q ≫ w.2.inv)
        (x.comp p q ≫ v.2.inv) := by
    rintro _ _ _ rfl rfl rfl
    simp
  exact key _ _ _ (dif_neg fun e => h' e.2) (dif_neg fun e => h e.1.symm)
    (dif_pos (⟨rfl, rfl⟩ : a = a ∧ c = c))

theorem changeEdge_comp_refl {a : ι} (v : x.EdgeIso (le_refl a)) :
    HEq ((x.changeEdge (le_refl a) v).comp (le_refl a) (le_refl a))
      (v.2.hom ▷ v.1 ≫ x.hom (le_refl a) ◁ v.2.hom ≫ x.comp (le_refl a) (le_refl a) ≫
        v.2.inv) :=
  congr_arg_heq (fun w : x.EdgeIso (le_refl a) => w.2.hom ▷ w.1 ≫
    x.hom (le_refl a) ◁ w.2.hom ≫ x.comp (le_refl a) (le_refl a) ≫ w.2.inv)
      (dif_pos (⟨rfl, rfl⟩ : a = a ∧ a = a))

end ChangeEdges

/-- The compatible braided equivalence on an edge of a simplex. -/
def edge (x : NondegenerateSimplex k ι) {i j : ι} (p : i ≤ j) : x.obj i ⟶ x.obj j :=
  letI := (x.hom p).of.property.1.1
  letI := (x.hom p).of.property.1.2
  letI := Functor.Monoidal.ofLaxMonoidal (functorOf (x.hom p))
  { functor := functorOf (x.hom p)
    braided := ⟨(x.hom p).of.property.2.2.2⟩
    equivalence := ⟨(x.hom p).of.property.2.1.1, (x.hom p).of.property.2.1.2,
      (x.hom p).of.property.2.2.1⟩
    iso := x.iso p
    isMonoidal := x.iso_isMonoidal p }

theorem toEquivalence_edge (x : NondegenerateSimplex k ι) {i j : ι} (p : i ≤ j) :
    Hom.toEquivalence (x.edge p) = x.hom p := rfl

theorem iso_edge (x : NondegenerateSimplex k ι) {i j : ι} (p : i ≤ j) :
    Hom.iso (x.edge p) = x.iso p := rfl

section Unit

variable {A B : SVectNondegenerate k} {f g : A.toBraidedFusionCat ⟶ B.toBraidedFusionCat}

instance isIso_natTrans_app (η : f ⟶ g) (X : A.carrier) : IsIso ((natTrans η).app X) := by
  have : IsIso (natTrans η) := inferInstance
  infer_instance

/-- The natural isomorphism of a cell. -/
def natIso (η : f ⟶ g) : functorOf f ≅ functorOf g := asIso (natTrans η)

instance isMonoidal_natIso (η : f ⟶ g) : NatTrans.IsMonoidal (natIso η).hom :=
  inferInstanceAs (NatTrans.IsMonoidal (natTrans η))

variable (x : NondegenerateSimplex k ι)

/-- The natural isomorphism on a triangle. -/
def compIso {i j l : ι} (p : i ≤ j) (q : j ≤ l) :
    functorOf (x.hom p) ⋙ functorOf (x.hom q) ≅ functorOf (x.hom (p.trans q)) :=
  natIso (x.comp p q)

/-- The edge from a vertex to itself, being isomorphic to its square, is isomorphic to the
identity. -/
def unitIso (i : ι) : x.hom (le_refl i) ≅ 𝟙 (x.obj i).toBraidedFusionCat :=
  letI := (x.hom (le_refl i)).of.property.2.2.1
  letI := (x.hom (le_refl i)).of.property.1.1
  letI := (x.hom (le_refl i)).of.property.1.2
  letI : NatTrans.IsMonoidal (x.compIso (le_refl i) (le_refl i)).hom :=
    isMonoidal_natIso (x.comp (le_refl i) (le_refl i))
  isoMk (Functor.isoIdOfSquare (x.compIso (le_refl i) (le_refl i)))
    (Functor.isMonoidal_isoIdOfSquare _)

theorem map_unitIso_hom_app (i : ι) (X : (x.obj i).carrier) :
    (functorOf (x.hom (le_refl i))).map ((natTrans (x.unitIso i).hom).app X) =
      (natTrans (x.comp (le_refl i) (le_refl i))).app X :=
  haveI := (x.hom (le_refl i)).of.property.2.2.1
  Functor.map_isoIdOfSquare_hom_app (x.compIso (le_refl i) (le_refl i)) X

theorem comp_refl_right {i j : ι} (p : i ≤ j) :
    x.comp p (le_refl j) = x.hom p ◁ (x.unitIso j).hom ≫ (Bicategory.rightUnitor (x.hom p)).hom := by
  refine hom_ext fun X => ?_
  have := (x.hom (le_refl j)).of.property.2.2.1
  apply (functorOf (x.hom (le_refl j))).map_injective
  have h := congrArg (fun η => (natTrans η).app X) (x.comp_assoc p (le_refl j) (le_refl j))
  have h' : (functorOf (x.hom (le_refl j))).map ((natTrans (x.comp p (le_refl j))).app X) ≫
      (natTrans (x.comp p (le_refl j))).app X =
      (natTrans (x.comp (le_refl j) (le_refl j))).app ((functorOf (x.hom p)).obj X) ≫
      (natTrans (x.comp p (le_refl j))).app X := h.trans (Category.id_comp _)
  refine ((cancel_mono ((x.compIso p (le_refl j)).hom.app X)).1 h').trans ?_
  refine (x.map_unitIso_hom_app j _).symm.trans (congrArg _ ?_)
  exact (Category.comp_id _).symm

theorem comp_refl_left {i j : ι} (p : i ≤ j) :
    x.comp (le_refl i) p = (x.unitIso i).hom ▷ x.hom p ≫ (Bicategory.leftUnitor (x.hom p)).hom := by
  refine hom_ext fun X => ?_
  have h := congrArg (fun η => (natTrans η).app X) (x.comp_assoc (le_refl i) (le_refl i) p)
  have h' : (functorOf (x.hom p)).map ((natTrans (x.comp (le_refl i) (le_refl i))).app X) ≫
      (natTrans (x.comp (le_refl i) p)).app X =
      (natTrans (x.comp (le_refl i) p)).app ((functorOf (x.hom (le_refl i))).obj X) ≫
      (natTrans (x.comp (le_refl i) p)).app X := h.trans (Category.id_comp _)
  have h₁ := (cancel_mono ((x.compIso (le_refl i) p).hom.app X)).1 h'
  have h₂ := (natTrans (x.comp (le_refl i) p)).naturality ((natTrans (x.unitIso i).hom).app X)
  refine ((cancel_epi ((x.compIso (le_refl i) p).hom.app
    ((functorOf (x.hom (le_refl i))).obj X))).1 ?_).trans (Category.comp_id _).symm
  refine Eq.trans ?_ h₂
  refine congrArg (· ≫ _) (h₁.symm.trans ?_)
  exact congrArg _ (x.map_unitIso_hom_app i X).symm

theorem iso_refl (i : ι) (e : (SuperVec k).1) :
    (x.iso (le_refl i)).hom.app e = (natTrans (x.unitIso i).hom).app ((x.obj i).embedding.obj e) := by
  have := (x.hom (le_refl i)).of.property.2.2.1
  apply (functorOf (x.hom (le_refl i))).map_injective
  exact ((cancel_mono _).1 (x.comp_iso (le_refl i) (le_refl i) e)).symm.trans
    (x.map_unitIso_hom_app i _).symm

/-- A simplex is determined by its edges, its vertices and its cells on triangles with three
different vertices. -/
theorem ext_of_lt {ι : Type} [PartialOrder ι] {x y : NondegenerateSimplex k ι}
    (h : x.obj = y.obj) (h₁ : ∀ {i j : ι} (p : i ≤ j), HEq (x.hom p) (y.hom p))
    (h₂ : ∀ {i j : ι} (p : i ≤ j), HEq (x.iso p) (y.iso p))
    (h₃ : ∀ i, HEq (x.comp (le_refl i) (le_refl i)) (y.comp (le_refl i) (le_refl i)))
    (h₄ : ∀ {i j l : ι} (p : i < j) (q : j < l),
      HEq (x.comp p.le q.le) (y.comp p.le q.le)) : x = y := by
  obtain ⟨X, F, a, ha, c, hc, hd⟩ := x
  obtain ⟨Y, G, b, hb, d, hc', hd'⟩ := y
  dsimp only at h h₁ h₂ h₃ h₄
  subst h
  obtain rfl : @F = @G := funext fun _ => funext fun _ => funext fun p => eq_of_heq (h₁ p)
  obtain rfl : @a = @b := funext fun _ => funext fun _ => funext fun p => eq_of_heq (h₂ p)
  let x : NondegenerateSimplex k ι := ⟨X, F, a, ha, c, hc, hd⟩
  let y : NondegenerateSimplex k ι := ⟨X, F, a, ha, d, hc', hd'⟩
  have hu : ∀ i, x.unitIso i = y.unitIso i := fun i => Iso.ext (hom_ext fun Z => by
    have := (F (le_refl i)).of.property.2.2.1
    apply (functorOf (F (le_refl i))).map_injective
    exact (x.map_unitIso_hom_app i Z).trans ((congrArg (fun η => (natTrans η).app Z)
      (eq_of_heq (h₃ i))).trans (y.map_unitIso_hom_app i Z).symm))
  obtain rfl : @c = @d := funext fun i => funext fun j => funext fun l => funext fun p =>
    funext fun q => by
      rcases p.eq_or_lt with rfl | p'
      · exact (x.comp_refl_left q).trans ((congrArg (fun e => Iso.hom e ▷ F q ≫ _) (hu i)).trans
          (y.comp_refl_left q).symm)
      · rcases q.eq_or_lt with rfl | q'
        · exact (x.comp_refl_right p).trans ((congrArg (fun e => F p ◁ Iso.hom e ≫ _) (hu j)).trans
            (y.comp_refl_right p).symm)
        · exact eq_of_heq (h₄ p' q')
  rfl

theorem pullback_pullback {κ μ : Type} [Preorder κ] [Preorder μ] (x : NondegenerateSimplex k ι)
    (f : κ →o ι) (g : μ →o κ) : (x.pullback f).pullback g = x.pullback (f.comp g) := rfl

/-- The inclusion of a face. -/
abbrev face {n : ℕ} (a : Fin (n + 2)) : Fin (n + 1) →o Fin (n + 2) := a.succAboveOrderEmb.toOrderHom

theorem hom_heq_of_pullback_eq {κ : Type} [Preorder κ] {x y : NondegenerateSimplex k ι}
    {f : κ →o ι} (h : x.pullback f = y.pullback f) {i j : κ} (p : i ≤ j) :
    HEq (x.hom (f.monotone p)) (y.hom (f.monotone p)) :=
  congr_arg_heq (fun z : NondegenerateSimplex k κ => z.hom p) h

theorem iso_heq_of_pullback_eq {κ : Type} [Preorder κ] {x y : NondegenerateSimplex k ι}
    {f : κ →o ι} (h : x.pullback f = y.pullback f) {i j : κ} (p : i ≤ j) :
    HEq (x.iso (f.monotone p)) (y.iso (f.monotone p)) :=
  congr_arg_heq (fun z : NondegenerateSimplex k κ => z.iso p) h

theorem comp_heq_of_pullback_eq {κ : Type} [Preorder κ] {x y : NondegenerateSimplex k ι}
    {f : κ →o ι} (h : x.pullback f = y.pullback f) {i j l : κ} (p : i ≤ j) (q : j ≤ l) :
    HEq (x.comp (f.monotone p) (f.monotone q)) (y.comp (f.monotone p) (f.monotone q)) :=
  congr_arg_heq (fun z : NondegenerateSimplex k κ => z.comp p q) h

/-- An edge is determined by its ends and the compatible equivalence. -/
theorem edge_ext {x y : NondegenerateSimplex k (Fin 2)}
    (h : ∀ a, x.pullback (face a) = y.pullback (face a))
    (h₁ : HEq (x.hom (zero_le_one' (Fin 2))) (y.hom (zero_le_one' (Fin 2))))
    (h₂ : HEq (x.iso (zero_le_one' (Fin 2))) (y.iso (zero_le_one' (Fin 2)))) : x = y := by
  have hf : ∀ i : Fin 2, ∃ a i', face a i' = i := by decide
  have hl : ∀ i j : Fin 2, i < j → i = 0 ∧ j = 1 := by decide
  refine ext_of_lt (funext fun i => ?_) (fun {i j} p => ?_) (fun {i j} p => ?_) (fun i => ?_)
    fun {i j l} p q => absurd (q.trans_le l.le_last) (by have := hl _ _ p; omega)
  · obtain ⟨a, i, rfl⟩ := hf i
    exact congrArg (fun z : NondegenerateSimplex k (Fin 1) => z.obj i) (h a)
  · rcases p.eq_or_lt with rfl | p
    · obtain ⟨a, i, rfl⟩ := hf i
      exact hom_heq_of_pullback_eq (h a) (le_refl i)
    · obtain ⟨rfl, rfl⟩ := hl _ _ p
      exact h₁
  · rcases p.eq_or_lt with rfl | p
    · obtain ⟨a, i, rfl⟩ := hf i
      exact iso_heq_of_pullback_eq (h a) (le_refl i)
    · obtain ⟨rfl, rfl⟩ := hl _ _ p
      exact h₂
  · obtain ⟨a, i, rfl⟩ := hf i
    exact comp_heq_of_pullback_eq (h a) (le_refl i) (le_refl i)

/-- A triangle is determined by its boundary and the cell on it. -/
theorem triangle_ext {x y : NondegenerateSimplex k (Fin 3)}
    (h : ∀ a, x.pullback (face a) = y.pullback (face a))
    (h' : HEq (x.comp (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide))
      (y.comp (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide))) : x = y := by
  have hf : ∀ i j : Fin 3, i ≤ j → ∃ a i' j', i' ≤ j' ∧ face a i' = i ∧ face a j' = j := by decide
  have hl : ∀ i j l : Fin 3, i < j → j < l → i = 0 ∧ j = 1 ∧ l = 2 := by decide
  refine ext_of_lt (funext fun i => ?_) (fun {i j} p => ?_) (fun {i j} p => ?_) (fun i => ?_)
    fun {i j l} p q => ?_
  · obtain ⟨a, i, -, -, rfl, -⟩ := hf i i le_rfl
    exact congrArg (fun z : NondegenerateSimplex k (Fin 2) => z.obj i) (h a)
  · obtain ⟨a, i, j, p', rfl, rfl⟩ := hf i j p
    exact hom_heq_of_pullback_eq (h a) p'
  · obtain ⟨a, i, j, p', rfl, rfl⟩ := hf i j p
    exact iso_heq_of_pullback_eq (h a) p'
  · obtain ⟨a, i, -, -, rfl, -⟩ := hf i i le_rfl
    exact comp_heq_of_pullback_eq (h a) (le_refl i) (le_refl i)
  · obtain ⟨rfl, rfl, rfl⟩ := hl _ _ _ p q
    exact h'

end Unit

/-- Whiskering by an equivalence on the left is injective. -/
theorem whiskerLeft_injective {A B C : SVectNondegenerate k}
    (f : A.toBraidedFusionCat ⟶ B.toBraidedFusionCat)
    {g g' : B.toBraidedFusionCat ⟶ C.toBraidedFusionCat} {η θ : g ⟶ g'} (h : f ◁ η = f ◁ θ) :
    η = θ := by
  refine hom_ext fun Y => ?_
  have := f.of.property.2.2.1
  let e := (functorOf f).objObjPreimageIso Y
  have hη := (natTrans η).naturality e.hom
  have hθ := (natTrans θ).naturality e.hom
  have h' : (natTrans η).app ((functorOf f).obj ((functorOf f).objPreimage Y)) =
      (natTrans θ).app ((functorOf f).obj ((functorOf f).objPreimage Y)) :=
    congrArg (fun η => (natTrans η).app ((functorOf f).objPreimage Y)) h
  have : IsIso ((functorOf g).map e.hom) := inferInstance
  exact (cancel_epi ((functorOf g).map e.hom)).1
    (hη.trans ((congrArg (· ≫ (functorOf g').map e.hom) h').trans hθ.symm))

/-- Whiskering by an equivalence on the right is injective. -/
theorem whiskerRight_injective {A B C : SVectNondegenerate k}
    {f f' : A.toBraidedFusionCat ⟶ B.toBraidedFusionCat} {η θ : f ⟶ f'}
    (g : B.toBraidedFusionCat ⟶ C.toBraidedFusionCat) (h : η ▷ g = θ ▷ g) : η = θ := by
  refine hom_ext fun X => ?_
  have := g.of.property.2.2.1
  exact (functorOf g).map_injective (congrArg (fun η => (natTrans η).app X) h)

theorem isIso_cell {A B : SVectNondegenerate k} {f g : A.toBraidedFusionCat ⟶ B.toBraidedFusionCat}
    (η : f ⟶ g) : IsIso η :=
  inferInstanceAs (IsIso (C := MonoidalCategory.BraidedEquivalenceGroupoid k A.carrier B.carrier) η)

/-- A tetrahedron is determined by any three of its faces. -/
theorem tetrahedron_ext {x y : NondegenerateSimplex k (Fin 4)} (b : Fin 4)
    (h : ∀ a, a ≠ b → x.pullback (face a) = y.pullback (face a)) : x = y := by
  have hf : ∀ b i j : Fin 4, i ≤ j →
      ∃ a i' j', a ≠ b ∧ i' ≤ j' ∧ face a i' = i ∧ face a j' = j := by decide
  have hl : ∀ b i j l : Fin 4, i < j → j < l →
      (∃ a i' j' l', a ≠ b ∧ i' ≤ j' ∧ j' ≤ l' ∧ face a i' = i ∧ face a j' = j ∧ face a l' = l) ∨
        i = face b 0 ∧ j = face b 1 ∧ l = face b 2 := by decide
  have h₀ : x.obj = y.obj := funext fun i => by
    obtain ⟨a, i, -, ha, -, rfl, -⟩ := hf b i i le_rfl
    exact congrArg (fun z : NondegenerateSimplex k (Fin 3) => z.obj i) (h a ha)
  have h₁ : ∀ {i j : Fin 4} (p : i ≤ j), HEq (x.hom p) (y.hom p) := fun {i j} p => by
    obtain ⟨a, i, j, ha, p', rfl, rfl⟩ := hf b i j p
    exact hom_heq_of_pullback_eq (h a ha) p'
  have h₂ : ∀ {i j : Fin 4} (p : i ≤ j), HEq (x.iso p) (y.iso p) := fun {i j} p => by
    obtain ⟨a, i, j, ha, p', rfl, rfl⟩ := hf b i j p
    exact iso_heq_of_pullback_eq (h a ha) p'
  have h₃ : ∀ i, HEq (x.comp (le_refl i) (le_refl i)) (y.comp (le_refl i) (le_refl i)) :=
    fun i => by
      obtain ⟨a, i, -, ha, -, rfl, -⟩ := hf b i i le_rfl
      exact comp_heq_of_pullback_eq (h a ha) (le_refl i) (le_refl i)
  have h₄ : ∀ {i j l : Fin 4} (p : i < j) (q : j < l),
      ¬ (i = face b 0 ∧ j = face b 1 ∧ l = face b 2) →
      HEq (x.comp p.le q.le) (y.comp p.le q.le) := fun {i j l} p q hn => by
    obtain ⟨a, i, j, l, ha, p', q', rfl, rfl, rfl⟩ := (hl b i j l p q).resolve_right hn
    exact comp_heq_of_pullback_eq (h a ha) p' q'
  refine ext_of_lt h₀ h₁ h₂ h₃ fun {i j l} p q => ?_
  by_cases hn : i = face b 0 ∧ j = face b 1 ∧ l = face b 2
  swap
  · exact h₄ p q hn
  have p₀ : (0 : Fin 4) < 1 := by decide
  have p₁ : (1 : Fin 4) < 2 := by decide
  have p₂ : (2 : Fin 4) < 3 := by decide
  have e := x.comp_assoc p₀.le p₁.le p₂.le
  have e' := y.comp_assoc p₀.le p₁.le p₂.le
  clear h
  obtain ⟨X, F, a, ha, c, hc, hd⟩ := x
  obtain ⟨Y, G, a', ha', d, hc', hd'⟩ := y
  dsimp only at h₀ h₁ h₂ h₃ h₄ e e' ⊢
  subst h₀
  obtain rfl : @F = @G := funext fun _ => funext fun _ => funext fun p => eq_of_heq (h₁ p)
  replace h₄ := fun {i j l : Fin 4} (p : i < j) (q : j < l) hn => eq_of_heq (h₄ p q hn)
  have := fun {i j : Fin 4} {f g : (X i).toBraidedFusionCat ⟶ (X j).toBraidedFusionCat}
    (η : f ⟶ g) => isIso_cell η
  refine heq_of_eq ?_
  obtain ⟨rfl, rfl, rfl⟩ := hn
  fin_cases b
  · rw [h₄ p₀ p₁ (by decide), h₄ (p₀.trans p₁) p₂ (by decide), h₄ p₀ (p₁.trans p₂) (by decide),
      e'] at e
    exact whiskerLeft_injective _ ((cancel_mono _).1 ((cancel_epi _).1 e)).symm
  · rw [h₄ p₀ p₁ (by decide), h₄ p₁ p₂ (by decide), h₄ p₀ (p₁.trans p₂) (by decide), ← e'] at e
    have := isIso_cell (d p₀.le p₁.le ▷ F p₂.le)
    exact (cancel_epi (d p₀.le p₁.le ▷ F p₂.le)).1 e
  · rw [h₄ p₀ p₁ (by decide), h₄ p₁ p₂ (by decide), h₄ (p₀.trans p₁) p₂ (by decide), e'] at e
    exact ((cancel_epi _).1 ((cancel_epi _).1 e)).symm
  · rw [h₄ p₁ p₂ (by decide), h₄ (p₀.trans p₁) p₂ (by decide), h₄ p₀ (p₁.trans p₂) (by decide),
      ← e'] at e
    have := isIso_cell (d (p₀.trans p₁).le p₂.le)
    exact whiskerRight_injective _ ((cancel_mono (d (p₀.trans p₁).le p₂.le)).1 e)

/-- A vertex is determined by its object and its self-edge. -/
theorem vertex_ext {x y : NondegenerateSimplex k (Fin 1)} (h : x.obj 0 = y.obj 0)
    (h₁ : HEq (x.hom (le_refl 0)) (y.hom (le_refl 0)))
    (h₂ : HEq (x.iso (le_refl 0)) (y.iso (le_refl 0)))
    (h₃ : HEq (x.comp (le_refl 0) (le_refl 0)) (y.comp (le_refl 0) (le_refl 0))) : x = y := by
  have hi : ∀ i : Fin 1, i = 0 := by decide
  refine ext_of_lt (funext fun i => ?_) (fun {i j} p => ?_) (fun {i j} p => ?_) (fun i => ?_)
    fun {i j _} p _ => absurd p (by rw [hi i, hi j]; exact lt_irrefl _)
  · rw [hi i]; exact h
  · obtain rfl := hi i; obtain rfl := hi j; exact h₁
  · obtain rfl := hi i; obtain rfl := hi j; exact h₂
  · obtain rfl := hi i; exact h₃

section Strings

variable {A B C : SVectNondegenerate k}

theorem ofString_pullback {κ : Type} [Preorder κ] (x : ι ⥤ SVectNondegenerate k) (f : κ →o ι) :
    (ofString x).pullback f = ofString (f.monotone.functor ⋙ x) := rfl

/-- Every compatible isomorphism of the composite of two equivalences with a third one is the
cell on a triangle with these edges. -/
theorem exists_triangle (f : A ⟶ B) (g : B ⟶ C) (h : A ⟶ C)
    (θ : Hom.toEquivalence f ≫ Hom.toEquivalence g ≅ Hom.toEquivalence h)
    (hθ : ∀ e, (natTrans θ.hom).app (A.embedding.obj e) ≫ (Hom.iso h).hom.app e =
      (Hom.iso (f ≫ g)).hom.app e) :
    ∃ x : NondegenerateSimplex k (Fin 3),
      x.pullback (face 2) = ofString (ComposableArrows.mk₁ f) ∧
      x.pullback (face 0) = ofString (ComposableArrows.mk₁ g) ∧
      x.pullback (face 1) = ofString (ComposableArrows.mk₁ h) ∧
      HEq (x.comp (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide)) θ.hom := by
  let s : ComposableArrows (SVectNondegenerate k) 2 := ComposableArrows.mk₂ f g
  let v : (ofString s).EdgeIso (show (0 : Fin 3) ≤ 2 by decide) :=
    ⟨Hom.toEquivalence h, θ.symm⟩
  refine ⟨(ofString s).changeEdge _ v, ?_, ?_, ?_, ?_⟩
  · rw [pullback_changeEdge _ _ _ _ (by decide), ofString_pullback]
    exact congrArg ofString (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id f)).symm)
  · rw [pullback_changeEdge _ _ _ _ (by decide), ofString_pullback]
    exact congrArg ofString (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id g)).symm)
  · refine edge_ext (fun a => ?_) ?_ ?_
    · rw [pullback_pullback, pullback_changeEdge _ _ _ _ (by revert a; decide), ofString_pullback, ofString_pullback]
      exact congrArg ofString (ComposableArrows.ext₀ (by fin_cases a <;> rfl))
    · exact heq_of_eq (changeEdge_hom _ _ v)
    · refine (changeEdge_iso _ _ v).trans (heq_of_eq (Iso.ext (NatTrans.ext (funext fun e => ?_))))
      refine (congrArg ((natTrans θ.inv).app _ ≫ ·) (hθ e).symm).trans ?_
      have h₁ : (natTrans θ.inv).app (A.embedding.obj e) ≫
          (natTrans θ.hom).app (A.embedding.obj e) = 𝟙 _ :=
        congrArg (fun η => (natTrans η).app (A.embedding.obj e)) θ.inv_hom_id
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans (Category.id_comp _))
  · refine (changeEdge_comp _ (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide) v
      (by decide) (by decide)).trans (heq_of_eq ?_)
    exact (congrArg (· ≫ θ.hom) (eqToHom_refl _ rfl)).trans (Category.id_comp _)

/-- Every vertex is joined to the one at its object whose self-edge is the identity. -/
theorem exists_edge_vertex (x : NondegenerateSimplex k (Fin 1)) :
    ∃ e : NondegenerateSimplex k (Fin 2), e.pullback (face 1) = x ∧
      e.pullback (face 0) = ofString (ComposableArrows.mk₀ (x.obj 0)) := by
  let z : NondegenerateSimplex k (Fin 2) := x.pullback ⟨fun _ => 0, monotone_const⟩
  let v : z.EdgeIso (le_refl 1) := ⟨𝟙 (x.obj 0).toBraidedFusionCat, (x.unitIso 0).symm⟩
  refine ⟨z.changeEdge (le_refl 1) v, ?_, ?_⟩
  · rw [pullback_changeEdge _ _ _ _ (by decide)]
    refine vertex_ext rfl HEq.rfl HEq.rfl HEq.rfl
  · refine vertex_ext rfl (heq_of_eq (changeEdge_hom _ _ v)) ?_ ?_
    · refine (changeEdge_iso _ _ v).trans (heq_of_eq (Iso.ext (NatTrans.ext (funext fun e => ?_))))
      exact (congrArg ((natTrans (x.unitIso 0).inv).app _ ≫ ·) (x.iso_refl 0 e)).trans
        (congrArg (fun η => (natTrans η).app ((x.obj 0).embedding.obj e)) (x.unitIso 0).inv_hom_id)
    · refine (changeEdge_comp_refl _ v).trans (heq_of_eq ?_)
      have h : (x.unitIso 0).inv ▷ 𝟙 _ ≫ x.hom (le_refl 0) ◁ (x.unitIso 0).inv ≫
          x.comp (le_refl 0) (le_refl 0) ≫ (x.unitIso 0).hom = (ρ_ (𝟙 _)).hom := by
        rw [x.comp_refl_right]
        simp
      have h' : ∀ X, (natTrans ((ofString (ComposableArrows.mk₀ (x.obj 0))).comp
          (le_refl 0) (le_refl 0))).app X = 𝟙 _ :=
        fun X => natTrans_eqToHom (A := x.obj 0) (B := x.obj 0) (congrArg Hom.toEquivalence
          ((ComposableArrows.mk₀ (x.obj 0)).map_comp (homOfLE (le_refl 0))
            (homOfLE (le_refl 0)))).symm X
      exact h.trans (hom_ext fun X => (h' X).symm)

end Strings

end NondegenerateSimplex

end HigherFusion
