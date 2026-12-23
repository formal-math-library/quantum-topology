import Canon.InfinityCat.SymmetricMonoidalCategory
import Canon.Lemmas.InfinityCat.CoCartesianFactor
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.Operators.Basic
import Canon.Lemmas.InfinityCat.Operators.ProductHomotopy
import Canon.Lemmas.InfinityCat.SymmetricMonoidal

/-!
# The homotopy category of a symmetric monoidal infinity-category is a category of operators

CoCartesian edges give universal arrows of the homotopy category of the total space, and the
Segal condition identifies the homotopy category of the fibre over `{*, 1, …, n}` with the
families of objects and morphisms of the fibre over `{*, 1}`.  So tuples exist and morphisms into
them are families of components.

See more: Lurie, *Higher algebra*, Remark 2.1.2.18 and Remark 2.1.2.20.

## Main results

* `InfinityCat.Operators.isOperatorCategory_homotopyIndex`: the statement.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

namespace Operators

variable (C : SymmetricMonoidalInfinityCategory.{u})

/-- The map to the nerve of pointed finite sets, with the nerve spelled out. -/
abbrev projNerve : C.total ⟶ nerve FinPtd.{u} := C.proj

instance quasicategory_total : Quasicategory C.total :=
  have : InnerFibration (projNerve C) := C.isSymmetricMonoidal.isCoCartesianFibration.1
  quasicategory_of_innerFibration (projNerve C)

instance quasicategory_fibre_proj (s : NFin.{u} _⦋0⦌) :
    Quasicategory (fibre C.proj s : SSet.{u}) :=
  have := C.isSymmetricMonoidal
  quasicategory_fibre C.proj s

/-- The class of an edge of the total space. -/
abbrev edgeClass {a b : C.total _⦋0⦌} (e : Edge a b) :
    Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.total) a ⟶
      Truncated.HomotopyCategory.mk b :=
  Truncated.HomotopyCategory.homMk e.toTruncated

/-- The pointed map below the class of an edge. -/
theorem homotopyIndex_map_edgeClass {a b : C.total _⦋0⦌} (e : Edge a b) :
    (homotopyIndex C.proj).map (edgeClass C e) = arrowBelow (projNerve C) e := by
  exact Category.id_comp _

/-- A coCartesian edge gives a universal arrow. -/
theorem isUniversalArrow_edgeClass {a b : C.total _⦋0⦌} {e : Edge a b}
    (he : IsCoCartesianEdge C.proj e.edge) :
    IsUniversalArrow (homotopyIndex C.proj) (edgeClass C e) := by
  intro c g ψ hψ
  obtain ⟨c, rfl⟩ : ∃ v, Truncated.HomotopyCategory.mk v = c :=
    Truncated.HomotopyCategory.mk_surjective c
  obtain ⟨f, rfl⟩ := TwoCells.exists_homMk_eq g
  replace hψ : arrowBelow (projNerve C) e ≫ ψ = arrowBelow (projNerve C) f :=
    ((congrArg (· ≫ ψ) (homotopyIndex_map_edgeClass C e)).symm.trans hψ).trans
      (homotopyIndex_map_edgeClass C f)
  have he' : IsCoCartesianEdge (projNerve C) e.edge := he
  obtain ⟨r, hr, ⟨s⟩⟩ := he'.exists_comp_eq f ψ hψ
  have hs : edgeClass C e ≫ edgeClass C r = edgeClass C f :=
    (TwoCells.nonempty_compStruct_iff e r f).1 ⟨s⟩
  refine ⟨edgeClass C r, ⟨(homotopyIndex_map_edgeClass C r).trans hr, hs⟩, ?_⟩
  rintro χ ⟨hχ, hχe⟩
  obtain ⟨r', rfl⟩ := TwoCells.exists_homMk_eq χ
  exact he'.eq_of_comp_eq (((homotopyIndex_map_edgeClass C r').symm.trans hχ).trans hr.symm)
    (hχe.trans hs.symm)

/-- A vertex of the total space lies over a given pointed finite set exactly when it lies in the
fibre. -/
theorem mem_fibre_iff {n : ℕ} (a : C.total _⦋0⦌) :
    a ∈ (fibre C.proj (NFin.pt n)).obj (op ⦋0⦌) ↔
      (homotopyIndex C.proj).obj (Truncated.HomotopyCategory.mk a) = FinPtd.of n := by
  rw [vertex_mem_fibre_iff]
  exact (Equiv.eq_symm_apply (nerveEquiv (C := FinPtd.{u})))

/-- A pointed map out of the image of a vertex is below an edge `f` of the base, and the class
of every edge over `f` out of the vertex lifts the map. -/
theorem exists_baseEdge (a : C.total _⦋0⦌) {d : FinPtd.{u}}
    (φ : (homotopyIndex C.proj).obj (Truncated.HomotopyCategory.mk a) ⟶ d) :
    ∃ f : NFin.{u} _⦋1⦌, NFin.{u}.δ 1 f = C.proj.app _ a ∧
      ∀ (b : C.total _⦋0⦌) (e' : Edge a b), C.proj.app _ e'.edge = f →
        (homotopyIndex C.proj).IsHomLift φ (edgeClass C e') := by
  let φ' : Edge (X := nerve FinPtd.{u}) ((projNerve C).app _ a) (nerveEquiv.symm d) :=
    Edge.mk (nerve.homEquiv.symm (show nerveEquiv ((projNerve C).app _ a) ⟶
      nerveEquiv (nerveEquiv.symm d) from φ ≫ eqToHom (nerveEquiv.apply_symm_apply d).symm)).edge
      (Edge.src_eq _) (Edge.tgt_eq _)
  refine ⟨φ'.edge, φ'.src_eq, fun b e' hpe => ?_⟩
  have htgt : (projNerve C).app _ b = nerveEquiv.symm d :=
    ((e'.map (projNerve C)).tgt_eq.symm.trans (congrArg _ hpe)).trans φ'.tgt_eq
  have hb : (homotopyIndex C.proj).obj (Truncated.HomotopyCategory.mk b) = d :=
    (congrArg nerveEquiv htgt).trans (nerveEquiv.apply_symm_apply d)
  refine IsHomLift.of_fac' _ _ _ rfl hb ?_
  refine (homotopyIndex_map_edgeClass C e').trans ?_
  have h2 : arrowBelow (projNerve C) e' ≫ eqToHom (congrArg nerveEquiv htgt) =
      φ ≫ eqToHom (nerveEquiv.apply_symm_apply d).symm := by
    let e'' : Edge (X := nerve FinPtd.{u}) ((projNerve C).app _ a) (nerveEquiv.symm d) :=
      Edge.mk (e'.map (projNerve C)).edge (e'.map (projNerve C)).src_eq
        ((e'.map (projNerve C)).tgt_eq.trans htgt)
    have h3 : nerve.homEquiv e'' =
        arrowBelow (projNerve C) e' ≫ eqToHom (congrArg nerveEquiv htgt) := by
      have : ∀ (y : (nerve FinPtd.{u}) _⦋0⦌) (hy : (projNerve C).app _ b = y),
          nerve.homEquiv (Edge.mk (X := nerve FinPtd.{u}) (e'.map (projNerve C)).edge
            (e'.map (projNerve C)).src_eq ((e'.map (projNerve C)).tgt_eq.trans hy)) =
          arrowBelow (projNerve C) e' ≫ eqToHom (congrArg nerveEquiv hy) := by
        rintro y rfl
        rw [eqToHom_refl, Category.comp_id]
        rfl
      exact this _ htgt
    rw [← h3, show e'' = φ' from Edge.ext hpe]
    exact nerve.homEquiv.apply_symm_apply _
  simp only [eqToHom_refl, Category.id_comp]
  refine (cancel_mono (eqToHom (congrArg nerveEquiv htgt))).1 (h2.trans ?_)
  exact (congrArg (φ ≫ ·) (eqToHom_trans _ _).symm).trans (Category.assoc _ _ _).symm

/-- Every pointed map out of an object has a coCartesian lift. -/
theorem exists_universalArrow (a : ((truncation 2).obj C.total).HomotopyCategory) {d : FinPtd.{u}}
    (φ : (homotopyIndex C.proj).obj a ⟶ d) :
    ∃ (b : _) (f : a ⟶ b), (homotopyIndex C.proj).IsStronglyCocartesian φ f := by
  obtain ⟨a, rfl⟩ : ∃ v, Truncated.HomotopyCategory.mk v = a :=
    Truncated.HomotopyCategory.mk_surjective a
  have := C.isSymmetricMonoidal
  obtain ⟨f, hf, hlift⟩ := exists_baseEdge C a φ
  obtain ⟨e, hsrc, hpe, he⟩ := this.isCoCartesianFibration.2 a f hf
  let e' : Edge a (C.total.δ 0 e) := Edge.mk e hsrc rfl
  exact ⟨_, edgeClass C e', (isUniversalArrow_edgeClass C (e := e') he).isStronglyCocartesian
    (hlift _ e' hpe)⟩

/-- The object of the homotopy category at a vertex of a fibre. -/
abbrev fibreObj {n : ℕ} (a : (fibre C.proj (NFin.pt n) : SSet.{u}) _⦋0⦌) :
    ((truncation 2).obj C.total).HomotopyCategory :=
  Truncated.HomotopyCategory.mk a.1

/-- The class in the total space of an edge of a fibre. -/
def fibreClass {n : ℕ} {x y : (fibre C.proj (NFin.pt n) : SSet.{u}) _⦋0⦌} (e : Edge x y) :
    fibreObj C x ⟶ fibreObj C y :=
  edgeClass C (e.map (fibre C.proj (NFin.pt n)).ι)

section Fibre

variable {C}

/-- The class in the total space of an edge of a fibre lies over the identity. -/
theorem map_edgeClass_fibre {n : ℕ} {x y : (fibre C.proj (NFin.pt n) : SSet.{u}) _⦋0⦌}
    (e : Edge x y) :
    (homotopyIndex C.proj).map (fibreClass C e) =
      eqToHom (((mem_fibre_iff C x.1).1 x.2).trans ((mem_fibre_iff C y.1).1 y.2).symm) := by
  refine (homotopyIndex_map_edgeClass C _).trans ?_
  have hx : (projNerve C).app _ x.1 = NFin.pt n := (vertex_mem_fibre_iff _ _ _).1 x.2
  have hy : (projNerve C).app _ y.1 = NFin.pt n := (vertex_mem_fibre_iff _ _ _).1 y.2
  have hedge : ((e.map (fibre C.proj (NFin.pt n)).ι).map (projNerve C)).edge =
      (nerve FinPtd.{u}).σ 0 (NFin.pt n) := by
    obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 e.edge.2
    obtain rfl : f = SimplexCategory.σ 0 := Subsingleton.elim _ _
    exact hf.symm
  suffices ∀ (p q : (nerve FinPtd.{u}) _⦋0⦌) (E : Edge p q) (r : (nerve FinPtd.{u}) _⦋0⦌)
      (hp : p = r) (hq : q = r), E.edge = (nerve FinPtd.{u}).σ 0 r →
      nerve.homEquiv E = eqToHom (congrArg nerveEquiv (hp.trans hq.symm)) from
    this _ _ _ _ hx hy hedge
  intro p q E r hp hq hE
  subst hp hq
  rw [show E = Edge.id q from Edge.ext hE]
  exact (nerve.homEquiv_id _).trans (eqToHom_refl _ _).symm

/-- A morphism over the identity between objects of a fibre is the class of an edge of the
fibre. -/
theorem exists_fibre_edge {n : ℕ} {x y : (fibre C.proj (NFin.pt n) : SSet.{u}) _⦋0⦌}
    (g : Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.total) x.1 ⟶
      Truncated.HomotopyCategory.mk y.1)
    (hg : (homotopyIndex C.proj).map g =
      eqToHom (((mem_fibre_iff C x.1).1 x.2).trans ((mem_fibre_iff C y.1).1 y.2).symm)) :
    ∃ e : Edge x y, fibreClass C e = g := by
  obtain ⟨f, rfl⟩ := TwoCells.exists_homMk_eq g
  rw [homotopyIndex_map_edgeClass] at hg
  have hx : (projNerve C).app _ x.1 = NFin.pt n := (vertex_mem_fibre_iff _ _ _).1 x.2
  have hy : (projNerve C).app _ y.1 = NFin.pt n := (vertex_mem_fibre_iff _ _ _).1 y.2
  have key : ∀ (p q : (nerve FinPtd.{u}) _⦋0⦌) (E : Edge p q) (r : (nerve FinPtd.{u}) _⦋0⦌)
      (hp : p = r) (hq : q = r),
      nerve.homEquiv E = eqToHom (congrArg nerveEquiv (hp.trans hq.symm)) →
      E.edge = (nerve FinPtd.{u}).σ 0 r := by
    intro p q E r hp hq hE
    subst hp hq
    exact congrArg Edge.edge
      (nerve.homEquiv.injective ((hE.trans (eqToHom_refl _ _)).trans (nerve.homEquiv_id _).symm) :
        E = Edge.id q)
  have hmem : f.edge ∈ (fibre C.proj (NFin.pt n)).obj (op ⦋1⦌) :=
    (Subcomplex.mem_ofSimplex_obj_iff _ _).2
      ⟨SimplexCategory.σ 0, (key _ _ (f.map (projNerve C)) _ hx hy hg).symm⟩
  exact ⟨Edge.mk ⟨f.edge, hmem⟩ (Subtype.ext f.src_eq) (Subtype.ext f.tgt_eq),
    congrArg (edgeClass C) (Edge.ext rfl)⟩

/-- Edges of a fibre that are homotopic in the total space are homotopic in the fibre. -/
theorem homMk_fibre_eq {n : ℕ} {x y : (fibre C.proj (NFin.pt n) : SSet.{u}) _⦋0⦌}
    {e e' : Edge x y}
    (h : fibreClass C e =
      fibreClass C e') :
    Truncated.HomotopyCategory.homMk e.toTruncated =
      Truncated.HomotopyCategory.homMk e'.toTruncated := by
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (e.map (fibre C.proj (NFin.pt n)).ι)
    (Edge.id y.1) (e'.map (fibre C.proj (NFin.pt n)).ι)).2
    ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans
      ((Category.comp_id _).trans h))
  have deg : ∀ (E : Edge x y), (projNerve C).app _ E.edge.1 =
      (nerve FinPtd.{u}).σ 0 (NFin.pt n) := fun E => by
    obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 E.edge.2
    obtain rfl : f = SimplexCategory.σ 0 := Subsingleton.elim _ _
    exact hf.symm
  have hs : (projNerve C).app _ s.simplex =
      (nerve FinPtd.{u}).σ 0 ((nerve FinPtd.{u}).σ 0 (NFin.pt n)) := by
    refine nerve_ext_two ?_ ?_
    · rw [← δ_naturality_apply, s.d₂]
      refine (deg e).trans ?_
      exact ((δ_comp_σ_of_gt_apply (S := nerve FinPtd.{u}) (n := 0) (i := 1) (j := 0)
        (by decide) _).trans (congrArg ((nerve FinPtd.{u}).σ 0)
          (δ_comp_σ_succ_apply (S := nerve FinPtd.{u}) (n := 0) 0 _))).symm
    · rw [← δ_naturality_apply, s.d₀]
      refine (σ_naturality_apply (projNerve C) 0 y.1).trans ?_
      refine (congrArg ((nerve FinPtd.{u}).σ 0) ((vertex_mem_fibre_iff C.proj _ _).1 y.2)).trans ?_
      exact (δ_comp_σ_self_apply 0 _).symm
  have hmem : s.simplex ∈ (fibre C.proj (NFin.pt n)).obj (op ⦋2⦌) :=
    (Subcomplex.mem_ofSimplex_obj_iff _ _).2
      ⟨SimplexCategory.σ 0 ≫ SimplexCategory.σ 0, by
        rw [op_comp, Functor.map_comp_apply]; exact hs.symm⟩
  have t : Edge.CompStruct e (Edge.id y) e' := Edge.CompStruct.mk ⟨s.simplex, hmem⟩
    (Subtype.ext s.d₂) (Subtype.ext (s.d₀.trans rfl)) (Subtype.ext s.d₁)
  exact ((Category.comp_id _).symm.trans
    (congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _).symm)).trans
    ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t⟩)

end Fibre

/-- The components of a coCartesian transformation over `ρ^i` are projections of a tuple. -/
theorem exists_tuple_of_associated {n : ℕ}
    {G : Fin n → ((fibre C.proj (NFin.pt n) : SSet.{u}) ⟶ fibre C.proj (NFin.pt 1))}
    (hG : ∀ i, IsAssociatedFunctor C.proj (NFin.rho n i) (G i)) :
    ∃ π : ∀ (a : (fibre C.proj (NFin.pt n) : SSet.{u}) _⦋0⦌) (i : Fin n),
        fibreObj C a ⟶ fibreObj C ((G i).app _ a),
      (∀ a, IsOperatorTuple (homotopyIndex C.proj) (π a)) ∧
        ∀ (a b : (fibre C.proj (NFin.pt n) : SSet.{u}) _⦋0⦌) (e : Edge a b) (i : Fin n),
          fibreClass C e ≫ π b i =
            π a i ≫ fibreClass C (e.map (G i)) := by
  choose h hh h₀ h₁ using hG
  let F : (⟨fibre C.proj (NFin.pt n), inferInstance⟩ : QCat.{u}) ⟶ ⟨C.total, inferInstance⟩ :=
    ObjectProperty.homMk (fibre C.proj (NFin.pt n)).ι
  let K : ∀ i, (⟨fibre C.proj (NFin.pt n), inferInstance⟩ : QCat.{u}) ⟶ ⟨C.total, inferInstance⟩ :=
    fun i => ObjectProperty.homMk (G i ≫ (fibre C.proj (NFin.pt 1)).ι)
  refine ⟨fun a i => HoCat.component (f := F) (g := K i) (h i) (h₀ i) (h₁ i) a, ?_, ?_⟩
  · intro a i
    let e : Edge a.1 ((G i).app _ a).1 :=
      TwoCells.componentEdge (f := F) (g := K i) (h i) (h₀ i) (h₁ i) a
    have he : IsCoCartesianEdge C.proj e.edge := (hh i).2 a
    refine (isUniversalArrow_edgeClass C (e := e) he).isStronglyCocartesian
      (IsHomLift.of_fac' _ _ _ ((mem_fibre_iff C a.1).1 a.2)
        ((mem_fibre_iff C _).1 ((G i).app _ a).2) ?_)
    refine (homotopyIndex_map_edgeClass C e).trans ?_
    have hedge : (e.map (projNerve C)).edge = (NFin.rho.{u} n i).edge :=
      (HoCat.component_comp_map (h i) C.proj a).symm.trans
        ((congrArg (fun t => SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const a)
          (𝟙 Δ[1]) ≫ t)) (hh i).1).trans (component_snd_yonedaEquiv_symm _ a))
    have key : ∀ (p q p' q' : (nerve FinPtd.{u}) _⦋0⦌) (E : Edge p q) (E' : Edge p' q')
        (hp : p = p') (hq : q = q'), E.edge = E'.edge →
          nerve.homEquiv E = eqToHom (congrArg nerveEquiv hp) ≫ nerve.homEquiv E' ≫
            eqToHom (congrArg nerveEquiv hq).symm := by
      intro p q p' q' E E' hp hq hE
      subst hp hq
      rw [Edge.ext hE, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    refine (key _ _ _ _ (e.map (projNerve C)) (NFin.rho.{u} n i)
      ((vertex_mem_fibre_iff _ _ _).1 a.2) ((vertex_mem_fibre_iff _ _ _).1 ((G i).app _ a).2)
      hedge).trans ?_
    exact congrArg₂ (fun s t => s ≫ t ≫ _) rfl (nerve.homEquiv_edgeMk (FinPtd.rho.{u} n i))
  · intro a b e i
    exact HoCat.component_natural (f := F) (g := K i) (h i) (h₀ i) (h₁ i) e

/-- An invertible edge of a fibre has invertible class in the total space. -/
theorem isIso_edgeClass_fibre {n : ℕ} {x y : (fibre C.proj (NFin.pt n) : SSet.{u}) _⦋0⦌}
    (e : Edge x y) (he : IsIso (Truncated.HomotopyCategory.homMk e.toTruncated)) :
    IsIso (fibreClass C e) :=
  ((Truncated.mapHomotopyCategory ((truncation 2).map (fibre C.proj (NFin.pt n)).ι)).mapIso
    (asIso (Truncated.HomotopyCategory.homMk e.toTruncated))).isIso_hom

/-- Homotopic edges of a fibre have equal classes in the total space. -/
theorem edgeClass_fibre_congr {n : ℕ} {x y : (fibre C.proj (NFin.pt n) : SSet.{u}) _⦋0⦌}
    {e e' : Edge x y} (h : Truncated.HomotopyCategory.homMk e.toTruncated =
      Truncated.HomotopyCategory.homMk e'.toTruncated) :
    fibreClass C e =
      fibreClass C e' :=
  congrArg (Truncated.mapHomotopyCategory ((truncation 2).map (fibre C.proj (NFin.pt n)).ι)).map h

/-- An object over `{*, 1, …, n}` is a vertex of the fibre. -/
theorem exists_fibreObj_eq {n : ℕ} (a : ((truncation 2).obj C.total).HomotopyCategory)
    (ha : (homotopyIndex C.proj).obj a = FinPtd.of n) :
    ∃ v : (fibre C.proj (NFin.pt n) : SSet.{u}) _⦋0⦌, fibreObj C v = a := by
  obtain ⟨v, rfl⟩ : ∃ v, Truncated.HomotopyCategory.mk v = a :=
    Truncated.HomotopyCategory.mk_surjective a
  exact ⟨⟨v, (mem_fibre_iff C v).2 ha⟩, rfl⟩

/-- The homotopy category of the total space of a symmetric monoidal infinity-category is a
category of operators. -/
theorem isOperatorCategory_homotopyIndex : IsOperatorCategory (homotopyIndex C.proj) where
  exists_lift a _ φ := exists_universalArrow C a φ
  exists_tuple {n} x hx := by
    obtain ⟨G, hG, hF⟩ := C.isSymmetricMonoidal.segal n
    obtain ⟨π₀, hπ₀, -⟩ := exists_tuple_of_associated C hG
    choose z hz using fun i => exists_fibreObj_eq C (x i) (hx i)
    obtain ⟨a, ha⟩ := exists_lift_family_of_isEquivalence hF z
    choose e he using ha
    obtain rfl : x = fun i => fibreObj C (z i) := funext fun i => (hz i).symm
    refine ⟨fibreObj C a, fun i => π₀ a i ≫ fibreClass C (e i),
      (mem_fibre_iff C a.1).1 a.2, fun i => ?_⟩
    have := hπ₀ a i
    have := this.toIsHomLift
    have := isIso_edgeClass_fibre C (e i) (he i)
    have hid : (homotopyIndex C.proj).IsHomLift (𝟙 (FinPtd.of.{u} 1))
        (fibreClass C (e i)) :=
      IsHomLift.of_fac' _ _ _ ((mem_fibre_iff C _).1 ((G i).app _ a).2)
        ((mem_fibre_iff C _).1 (z i).2) ((map_edgeClass_fibre (e i)).trans (by simp))
    exact ((isUniversalArrow_of_isStronglyCocartesian (hπ₀ a i)).comp
      (isUniversalArrow_of_isIso _)).isStronglyCocartesian inferInstance
  existsUnique_components {n a x} π ha hπ b φ f hf := by
    obtain ⟨G, hG, hF⟩ := C.isSymmetricMonoidal.segal n
    obtain ⟨π₀, hπ₀, hnat⟩ := exists_tuple_of_associated C hG
    obtain ⟨va, rfl⟩ := exists_fibreObj_eq C a ha
    choose z hz using fun i => exists_fibreObj_eq C (x i) (hπ.obj_member i)
    obtain rfl : x = fun i => fibreObj C (z i) := funext fun i => (hz i).symm
    let P := (homotopyIndex C.proj)
    let one : ∀ {v w : (fibre C.proj (NFin.pt 1) : SSet.{u}) _⦋0⦌},
        P.obj (fibreObj C v) ⟶ P.obj (fibreObj C w) := fun {v w} =>
      eqToHom (((mem_fibre_iff C v.1).1 v.2).trans ((mem_fibre_iff C w.1).1 w.2).symm)
    have mapπ₀ : ∀ (v : (fibre C.proj (NFin.pt n) : SSet.{u}) _⦋0⦌) (i : Fin n),
        P.map (π₀ v i) = eqToHom ((mem_fibre_iff C v.1).1 v.2) ≫ FinPtd.rho.{u} n i ≫
          eqToHom ((mem_fibre_iff C _).1 ((G i).app _ v).2).symm := fun v i =>
      have := (hπ₀ v i).toIsHomLift
      IsHomLift.fac' P (FinPtd.rho.{u} n i) (π₀ v i)
    have mapπ : ∀ i, P.map (π i) = eqToHom ((mem_fibre_iff C va.1).1 va.2) ≫
        FinPtd.rho.{u} n i ≫ eqToHom ((mem_fibre_iff C _).1 (z i).2).symm := fun i =>
      have := (hπ i).toIsHomLift
      IsHomLift.fac' P (FinPtd.rho.{u} n i) (π i)
    -- comparison of the given tuple with the standard one
    choose θ hθ hθπ using fun i => (isUniversalArrow_of_isStronglyCocartesian (hπ₀ va i)
      (fibreObj C (z i)) (π i) one (by
        change P.map (π₀ va i) ≫ one = P.map (π i)
        rw [mapπ₀, mapπ]; simp [one])).exists
    have hθiso : ∀ i, IsIso (θ i) := fun i => by
      have := hπ₀ va i
      have hlift : P.IsHomLift (𝟙 (FinPtd.of.{u} 1)) (θ i) :=
        IsHomLift.of_fac' P _ _ ((mem_fibre_iff C _).1 ((G i).app _ va).2)
          ((mem_fibre_iff C _).1 (z i).2) (by rw [hθ i]; simp [one])
      have : P.IsStronglyCocartesian (FinPtd.rho.{u} n i ≫ 𝟙 (FinPtd.of.{u} 1))
          (π₀ va i ≫ θ i) := by
        rw [hθπ i, Category.comp_id]; exact hπ i
      have : P.IsStronglyCocartesian (𝟙 (FinPtd.of.{u} 1)) (θ i) :=
        Functor.IsStronglyCocartesian.of_comp P (f := FinPtd.rho.{u} n i) (φ := π₀ va i)
      exact Functor.IsStronglyCocartesian.isIso_of_base_isIso P (𝟙 (FinPtd.of.{u} 1)) (θ i)
    -- factor the given morphisms through a coCartesian lift
    obtain ⟨b', l, hl⟩ := exists_universalArrow C b φ
    have hl' : P.IsHomLift φ l := hl.toIsHomLift
    obtain ⟨vb, rfl⟩ := exists_fibreObj_eq C b' (IsHomLift.codomain_eq P φ l)
    have lu := isUniversalArrow_of_isStronglyCocartesian hl
    have mapl : P.map l = φ ≫ eqToHom ((mem_fibre_iff C vb.1).1 vb.2).symm := by
      rw [IsHomLift.fac' P φ l]; simp
    choose g hg hgl using fun i => (lu (fibreObj C (z i)) (f i)
      (eqToHom ((mem_fibre_iff C vb.1).1 vb.2) ≫ FinPtd.rho.{u} n i ≫
        eqToHom ((mem_fibre_iff C _).1 (z i).2).symm) (by
        have := hf i
        change P.map l ≫ _ = P.map (f i)
        rw [mapl, IsHomLift.fac' P (φ ≫ FinPtd.rho.{u} n i) (f i)]; simp)).exists
    choose v hv hvg using fun i => (isUniversalArrow_of_isStronglyCocartesian (hπ₀ vb i)
      (fibreObj C (z i)) (g i) one (by
        change P.map (π₀ vb i) ≫ one = P.map (g i)
        rw [mapπ₀, hg]; simp [one])).exists
    choose ε hε using fun i => exists_fibre_edge (v i ≫ inv (θ i)) (by
      have hinv : P.map (inv (θ i)) =
          eqToHom (((mem_fibre_iff C _).1 (z i).2).trans
            ((mem_fibre_iff C _).1 ((G i).app _ va).2).symm) := by
        have h1 : P.map (θ i) ≫ P.map (inv (θ i)) = 𝟙 _ := by
          rw [← P.map_comp, IsIso.hom_inv_id, P.map_id]
        rw [hθ i] at h1
        exact (cancel_epi one).1 (h1.trans (by simp [one]))
      rw [Functor.map_comp, hv i]
      change one ≫ P.map (inv (θ i)) = _
      rw [hinv]; simp [one])
    obtain ⟨ed, hed⟩ := exists_edge_family_of_isEquivalence hF ε
    let u₀ := fibreClass C ed
    have hu₀ : ∀ i, u₀ ≫ π i = g i := fun i => by
      rw [← hθπ i, ← Category.assoc, hnat, Category.assoc, edgeClass_fibre_congr C (hed i), hε i,
        Category.assoc, IsIso.inv_hom_id, Category.comp_id, hvg i]
    refine ⟨l ≫ u₀, ⟨?_, fun i => by rw [Category.assoc, hu₀, hgl]⟩, ?_⟩
    · refine IsHomLift.of_fac' P φ _ rfl ((mem_fibre_iff C va.1).1 va.2) ?_
      rw [Functor.map_comp]
      rw [mapl, map_edgeClass_fibre]; simp
    rintro h ⟨hlift, hh⟩
    obtain ⟨u', hu', hlu'⟩ := (lu (fibreObj C va) h
      (eqToHom (((mem_fibre_iff C vb.1).1 vb.2).trans ((mem_fibre_iff C va.1).1 va.2).symm)) (by
        change P.map l ≫ _ = P.map h
        rw [mapl, IsHomLift.fac' P φ h]; simp)).exists
    obtain ⟨ed', hed'⟩ := exists_fibre_edge (x := vb) (y := va) u' hu'
    have hg' : ∀ i, u' ≫ π i = g i := fun i => lu.hom_ext (by
      change P.map (u' ≫ π i) = P.map (g i)
      rw [Functor.map_comp, mapπ i, hg i]
      rw [hu']; simp) (by rw [reassoc_of% hlu', hh i, hgl i])
    have hed'' : ∀ i, Truncated.HomotopyCategory.homMk (ed'.map (G i)).toTruncated =
        Truncated.HomotopyCategory.homMk (ε i).toTruncated := fun i => by
      refine homMk_fibre_eq ?_
      rw [hε i, ← cancel_mono (θ i), Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      refine (isUniversalArrow_of_isStronglyCocartesian (hπ₀ vb i)).hom_ext ?_ ?_
      · rw [Functor.map_comp, map_edgeClass_fibre, hθ i, hv i]; simp [one]
      · rw [reassoc_of% (hnat vb va ed' i).symm, hθπ i, hed', hg' i, hvg i]
    have hE : Truncated.HomotopyCategory.homMk ed'.toTruncated =
        Truncated.HomotopyCategory.homMk ed.toTruncated :=
      homMk_eq_of_isEquivalence hF fun i => (hed'' i).trans (hed i).symm
    rw [← hlu', ← hed', edgeClass_fibre_congr C hE]

end Operators

end InfinityCat
