import Canon.Lemmas.InfinityCat.SpacesComponents
import Canon.Lemmas.InfinityCat.Subdiagram.Basic
import Canon.Lemmas.InfinityCat.Subdiagram.Values
import Mathlib.Logic.Small.Set

/-!
# Small subdiagrams of diagrams of spaces

For a shape `K` with small sets of simplices, small sets of seeds and of further operations, a
small set of Kan complexes bounds the following: in every diagram of spaces of shape `K` the
seeds lie in a subdiagram whose values are among these Kan complexes, closed under the
operations and embedded at every vertex.

The subdiagram consists of the values of terms in the seeds, the operations, the action of the
simplices of the mapping objects that occur in the diagram, the simplicial operators and chosen
fillers of horns.

## Main results

* `CoherentNerve.Subdiagram.isClosed_of_mapsTo`: subdiagrams of diagrams of spaces.
* `CoherentNerve.Subdiagram.exists_bounded`: the bound.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite SSet
  InfinityCat

noncomputable section

namespace CoherentNerve.Subdiagram

variable {K : SSet.{u + 1}} {p : K ⟶ SimplicialNerve Kan.{u}}

/-- The simplices of the values of a diagram of spaces at the vertices of its shape. -/
abbrev Element (p : K ⟶ SimplicialNerve Kan.{u}) : Type (u + 1) :=
  Σ (a : K _⦋0⦌) (e : SimplexCategoryᵒᵖ), (objAt p a).obj.obj e

/-- The simplices in the images of a family. -/
def Family.image (F : Family p) : Set (Element p) :=
  {x | ∃ z, (F.hom x.1).hom.app x.2.1 z = x.2.2}

/-- Simplices of mapping objects into the source of an injection are determined by their
composites with it. -/
theorem eq_of_sComp_eq_of_injective {X A Y : Kan.{u}} (ι : A ⟶ Y)
    (hι : ∀ e, Function.Injective (ι.hom.app e)) {d : SimplexCategoryᵒᵖ}
    {y y' : (sHom X A).obj d} (h : sComp y (constSimplex ι d) = sComp y' (constSimplex ι d)) :
    y = y' := by
  refine Functor.functorHom_ext fun e f => ?_
  ext z
  exact hι e (congrArg (fun s : (sHom X Y).obj d => s.app e f z) h)

/-- A simplex of a mapping object with values in the image of an injection lifts along it. -/
theorem exists_sComp_eq_of_mem_range {X A Y : Kan.{u}} (ι : A ⟶ Y)
    (hι : ∀ e, Function.Injective (ι.hom.app e)) {d : SimplexCategoryᵒᵖ} (x : (sHom X Y).obj d)
    (hx : ∀ e (f : d ⟶ e) z, x.app e f z ∈ Set.range (ι.hom.app e)) :
    ∃ y : (sHom X A).obj d, sComp y (constSimplex ι d) = x := by
  choose l hl using hx
  refine ⟨⟨fun e f => ↾(l e f), fun {e e'} θ f => ?_⟩, ?_⟩
  · ext z
    apply hι
    change ι.hom.app e' (l e' (f ≫ θ) (X.obj.map θ z)) = ι.hom.app e' (A.obj.map θ (l e f z))
    rw [hl, NatTrans.naturality_apply ι.hom, hl]
    exact ConcreteCategory.congr_hom (x.naturality θ f) _
  · refine Functor.functorHom_ext fun e f => ?_
    ext z
    exact hl e f z

/-- A family of injections whose images are stable under the simplices of mapping objects of a
diagram of spaces is closed. -/
theorem isClosed_of_mapsTo {F : Family p}
    (hinj : ∀ a e, Function.Injective ((F.hom a).hom.app e))
    (hmaps : ∀ (n : SimplexCategoryᵒᵖ) (σ : K.obj n) (i j : ULift.{u} (Fin (n.unop.len + 1)))
      (d : SimplexCategoryᵒᵖ) (w : (Chains i j).obj d) (e : SimplexCategoryᵒᵖ) (f : d ⟶ e)
      (z : (F.obj (vert σ i)).obj.obj e),
      ∃ z', (F.hom (vert σ j)).hom.app e z' =
        (arrowValue p σ i j w).app e f ((F.hom (vert σ i)).hom.app e z)) :
    F.IsClosed where
  cancel a _ _ _ _ h := eq_of_sComp_eq_of_injective _ (hinj a) h
  exists_lift n σ i j d w :=
    exists_sComp_eq_of_mem_range _ (hinj _) _ fun e f z => hmaps n σ i j d w e f z

open modelCategoryQuillen in
/-- A simplicial set in which all horns have fillers is a Kan complex. -/
theorem kanComplex_of_fillers {Z : SSet.{u}}
    (h : ∀ (n : ℕ) (k : Fin (n + 2)) (φ : (Λ[n + 1, k] : SSet.{u}) ⟶ Z),
      ∃ ψ, φ = Λ[n + 1, k].ι ≫ ψ) :
    SSet.KanComplex Z := by
  refine (HomotopicalAlgebra.isFibrant_iff _).2 ⟨?_⟩
  rw [fibrations_eq]
  intro _ _ _ hf
  simp only [J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨k⟩⟩ := hf
  refine ⟨fun {t _} _ ↦ ?_⟩
  obtain ⟨ψ, hψ⟩ := h n k t
  exact ⟨⟨{
    l := ψ
    fac_left := hψ.symm
    fac_right := by subsingleton }⟩⟩

/-- Simplicial sets whose sets of simplices are subsets of `W`, given by a small amount of
data. -/
structure Carrier (W : Type u) : Type u where
  /-- The simplices. -/
  set : ℕ → Set W
  /-- The simplicial operators. -/
  map {e e' : SimplexCategoryᵒᵖ} (θ : e ⟶ e') : set e.unop.len → set e'.unop.len
  map_id (e : SimplexCategoryᵒᵖ) (z : set e.unop.len) : map (𝟙 e) z = z
  map_comp {e e' e'' : SimplexCategoryᵒᵖ} (θ : e ⟶ e') (θ' : e' ⟶ e'') (z : set e.unop.len) :
    map (θ ≫ θ') z = map θ' (map θ z)

/-- The simplicial set of a carrier. -/
def Carrier.toSSet {W : Type u} (c : Carrier W) : SSet.{u} where
  obj e := c.set e.unop.len
  map θ := ↾(c.map θ)
  map_id e := by ext z; exact congrArg Subtype.val (c.map_id e z)
  map_comp θ θ' := by ext z; exact congrArg Subtype.val (c.map_comp θ θ' z)

/-- The Kan complexes with simplices in `W`. -/
def bound (W : Type u) : Set Kan.{u} :=
  Set.range fun c : {c : Carrier W // SSet.KanComplex c.toSSet} => ⟨c.1.toSSet, c.2⟩

/-- The bound is small. -/
instance small_bound (W : Type u) : Small.{u} (bound W) :=
  inferInstanceAs (Small.{u} (Set.range _))

/-- A subcomplex of a Kan complex all of whose simplices are values of a map from `W` that is
itself a Kan complex is isomorphic to a member of the bound. -/
theorem exists_mem_bound {W : Type u} {X : Kan.{u}} (A : X.obj.Subcomplex)
    (ev : ∀ e : ℕ, W → Option (X.obj _⦋e⦌))
    (hev : ∀ (e : ℕ) (z : X.obj _⦋e⦌), z ∈ A.obj (op ⦋e⦌) → ∃ t, ev e t = some z)
    (hA : SSet.KanComplex (A : SSet.{u})) :
    ∃ Z ∈ bound W, ∃ ι : Z ⟶ X, (∀ e, Function.Injective (ι.hom.app e)) ∧
      ∀ e, Set.range (ι.hom.app e) = A.obj e := by
  choose sec hsec using hev
  let S : ℕ → Set W := fun e =>
    Set.range fun z : A.obj (op ⦋e⦌) => sec e z.1 z.2
  have hinj : ∀ e, Function.Injective fun z : A.obj (op ⦋e⦌) => sec e z.1 z.2 := fun e z z' h =>
    Subtype.ext (Option.some_injective _ ((hsec e z.1 z.2).symm.trans
      ((congrArg (ev e) h).trans (hsec e z'.1 z'.2))))
  let eqv : ∀ e : SimplexCategoryᵒᵖ, A.obj e ≃ S e.unop.len := fun e =>
    Equiv.ofInjective _ (hinj e.unop.len)
  let c : Carrier W :=
    { set := S
      map := fun {e e'} θ z => eqv e' ((A : SSet.{u}).map θ ((eqv e).symm z))
      map_id := fun e z => (congrArg (eqv e)
        (Functor.map_id_apply (A : SSet.{u}) _ ((eqv e).symm z))).trans ((eqv e).apply_symm_apply z)
      map_comp := fun {e e' e''} θ θ' z => congrArg (eqv e'')
        ((Functor.map_comp_apply (A : SSet.{u}) θ θ' ((eqv e).symm z)).trans
          (congrArg _ ((eqv e').symm_apply_apply _).symm)) }
  let iso : c.toSSet ≅ (A : SSet.{u}) :=
    NatIso.ofComponents (fun e => (eqv e).symm.toIso) fun {e e'} θ => by
      ext z
      exact (eqv e').symm_apply_apply _
  have hc : SSet.KanComplex c.toSSet := kanComplex_of_fillers fun n k φ => by
    obtain ⟨ψ, hψ⟩ := SSet.KanComplex.hornFilling (φ ≫ iso.hom)
    exact ⟨ψ ≫ iso.inv, by rw [← Category.assoc, ← hψ, Category.assoc, iso.hom_inv_id,
      Category.comp_id]⟩
  refine ⟨⟨c.toSSet, hc⟩, ⟨⟨c, hc⟩, rfl⟩,
    ObjectProperty.homMk (iso.hom ≫ A.ι), fun e z z' h => ?_, fun e => ?_⟩
  · exact (eqv e).symm.injective (Subtype.ext h)
  · ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ((eqv e).symm z).2
    · exact fun hx => ⟨eqv e ⟨x, hx⟩, congrArg Subtype.val ((eqv e).symm_apply_apply ⟨x, hx⟩)⟩

/-- The places where a simplex of a mapping object occurs in a diagram and can act. -/
abbrev ActionIndex (K : SSet.{u + 1}) : Type (u + 1) :=
  Σ (n : SimplexCategoryᵒᵖ) (_ : K.obj n) (i j : ULift.{u} (Fin (n.unop.len + 1)))
    (d : SimplexCategoryᵒᵖ) (_ : (Chains i j).obj d) (e : SimplexCategoryᵒᵖ), (d ⟶ e)

/-- The simplicial operators at the vertices of a shape. -/
abbrev OperatorIndex (K : SSet.{u + 1}) : Type (u + 1) :=
  Σ (_ : K _⦋0⦌) (e e' : SimplexCategoryᵒᵖ), (e ⟶ e')

/-- The kinds of horns at the vertices of a shape. -/
abbrev HornIndex (K : SSet.{u + 1}) : Type (u + 1) :=
  Σ (_ : K _⦋0⦌) (n : ℕ), Fin (n + 2)

variable (K) in
/-- A small set of Kan complexes bounds subdiagrams of diagrams of shape `K` generated by
`I`-indexed seeds under operations indexed by `Ω`. -/
theorem exists_bounded (hK : ∀ n, Small.{u} (K.obj n)) (I Ω : Type u) (ar : Ω → Type u) :
    ∃ V : Set Kan.{u}, Small.{u} V ∧ ∀ (p : K ⟶ SimplicialNerve Kan.{u}) (s : I → Element p)
      (op : ∀ o, (ar o → Element p) → Option (Element p)),
      ∃ F : Family p, F.IsClosed ∧ (∀ a, F.obj a ∈ V) ∧
        (∀ a e, Function.Injective ((F.hom a).hom.app e)) ∧ (∀ i, s i ∈ F.image) ∧
        ∀ o x, (∀ r, x r ∈ F.image) → ∀ y, op o x = some y → y ∈ F.image := by
  have hfin : ∀ α : Type, Small.{u} α := fun α => ⟨⟨ULift.{u} α, ⟨Equiv.ulift.symm⟩⟩⟩
  have : ∀ n, Small.{u} (K.obj n) := hK
  have : Small.{u} (K _⦋0⦌) := hK _
  have := hfin SimplexCategoryᵒᵖ
  let B : Type (u + 1) := ActionIndex K ⊕ (OperatorIndex K ⊕ HornIndex K)
  let arB : B → Type u :=
    Sum.elim (fun _ => PUnit) (Sum.elim (fun _ => PUnit)
      fun h => ULift.{u} {c : Fin (h.2.1 + 2) // c ≠ h.2.2})
  let Ω' : Type u := Ω ⊕ Shrink.{u} B
  let ar' : Ω' → Type u := Sum.elim ar fun o => arB ((equivShrink B).symm o)
  refine ⟨bound (SeedExpr I Ω' ar'), inferInstance, fun p s op' => ?_⟩
  classical
  let act (q : ActionIndex K) (y : PUnit.{u + 1} → Element p) : Option (Element p) :=
    match q with
    | ⟨_, σ, i, j, _, w, e, f⟩ =>
      if h : ∃ z : (objAt p (vert σ i)).obj.obj e, y PUnit.unit = ⟨vert σ i, e, z⟩ then
        some ⟨vert σ j, e, (arrowValue p σ i j w).app e f h.choose⟩
      else none
  let opr (q : OperatorIndex K) (y : PUnit.{u + 1} → Element p) : Option (Element p) :=
    match q with
    | ⟨a, e, e', θ⟩ =>
      if h : ∃ z : (objAt p a).obj.obj e, y PUnit.unit = ⟨a, e, z⟩ then
        some ⟨a, e', (objAt p a).obj.map θ h.choose⟩
      else none
  let horn' (q : HornIndex K)
      (y : ULift.{u} {c : Fin (q.2.1 + 2) // c ≠ q.2.2} → Element p) : Option (Element p) :=
    if h : ∃ x : (objAt p q.1).obj _⦋q.2.1 + 1⦌, ∀ c, y c =
        ⟨q.1, op ⦋q.2.1⦌, (objAt p q.1).obj.map (SimplexCategory.δ c.down.1).op x⟩ then
      some ⟨q.1, op ⦋q.2.1 + 1⦌, h.choose⟩
    else none
  let opB : ∀ b : B, (arB b → Element p) → Option (Element p) := fun b =>
    match b with
    | .inl q => act q
    | .inr (.inl q) => opr q
    | .inr (.inr q) => horn' q
  let opAll : ∀ o : Ω', (ar' o → Element p) → Option (Element p) := fun o =>
    match o with
    | .inl o => op' o
    | .inr o => opB ((equivShrink B).symm o)
  let T : Set (Element p) := values ar' s opAll
  have hB : ∀ (b : B) (y : arB b → Element p), (∀ r, y r ∈ T) → ∀ z, opB b y = some z → z ∈ T := by
    intro b
    obtain ⟨o, rfl⟩ := (equivShrink B).symm.surjective b
    exact fun y hy z hz => mem_values (o := Sum.inr o) hy hz
  have hmap : ∀ (a : K _⦋0⦌) (e e' : SimplexCategoryᵒᵖ) (θ : e ⟶ e') (z : (objAt p a).obj.obj e),
      (⟨a, e, z⟩ : Element p) ∈ T → (⟨a, e', (objAt p a).obj.map θ z⟩ : Element p) ∈ T := by
    intro a e e' θ z hz
    refine hB (.inr (.inl ⟨a, e, e', θ⟩)) (fun _ => ⟨a, e, z⟩) (fun _ => hz) _ ?_
    have h : ∃ z' : (objAt p a).obj.obj e, (⟨a, e, z⟩ : Element p) = ⟨a, e, z'⟩ := ⟨z, rfl⟩
    refine (dif_pos h).trans ?_
    rw [← eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 h.choose_spec).2)).2]
  let A : ∀ a, (objAt p a).obj.Subcomplex := fun a =>
    { obj := fun e => {z | (⟨a, e, z⟩ : Element p) ∈ T}
      map := fun {e e'} θ z hz => hmap a e e' θ z hz }
  have hKan : ∀ a, SSet.KanComplex (A a : SSet.{u}) := fun a => by
    have : SSet.KanComplex (objAt p a).obj := (objAt p a).property
    refine kanComplex_of_fillers fun n k φ => ?_
    obtain ⟨ψ, hψ⟩ := SSet.KanComplex.hornFilling (φ ≫ (A a).ι)
    have hψc : ∀ (c : Fin (n + 2)) (hc : c ≠ k), (φ.app _ (horn.face k c hc)).1 =
        (objAt p a).obj.map (SimplexCategory.δ c).op (yonedaEquiv ψ) := fun c hc => by
      refine Eq.trans ?_ ((congrArg (fun g : (Λ[n + 1, k] : SSet.{u}) ⟶ _ =>
        g.app _ (horn.face k c hc)) ((congrArg (Λ[n + 1, k].ι ≫ ·)
          (yonedaEquiv.symm_apply_apply ψ)))).symm.trans
        (ι_comp_yonedaEquiv_symm_app_face k c hc _))
      rw [← hψ]
      rfl
    let y : ULift.{u} {c : Fin (n + 2) // c ≠ k} → Element p := fun c =>
      ⟨a, op ⦋n⦌, (objAt p a).obj.map (SimplexCategory.δ c.down.1).op (yonedaEquiv ψ)⟩
    have h : ∃ x : (objAt p a).obj _⦋n + 1⦌, ∀ c, y c =
        ⟨a, op ⦋n⦌, (objAt p a).obj.map (SimplexCategory.δ c.down.1).op x⟩ :=
      ⟨yonedaEquiv ψ, fun _ => rfl⟩
    have hmem : (⟨a, op ⦋n + 1⦌, h.choose⟩ : Element p) ∈ T :=
      hB (.inr (.inr ⟨a, n, k⟩)) y (fun c => by
        change (⟨a, _, _⟩ : Element p) ∈ T
        rw [← hψc c.down.1 c.down.2]
        exact (φ.app _ (horn.face k c.down.1 c.down.2)).2) _ (dif_pos h)
    refine ⟨yonedaEquiv.symm (⟨h.choose, hmem⟩ : (A a : SSet.{u}) _⦋n + 1⦌),
      horn.hom_ext _ _ fun c hc => Subtype.ext ?_⟩
    refine (hψc c hc).trans (Eq.trans ?_ (congrArg Subtype.val
      (ι_comp_yonedaEquiv_symm_app_face (X := (A a : SSet.{u})) k c hc ⟨h.choose, hmem⟩)).symm)
    exact eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq
      (Sigma.mk.inj_iff.1 (h.choose_spec ⟨⟨c, hc⟩⟩)).2)).2
  let ev : ∀ (a : K _⦋0⦌) (e : ℕ), SeedExpr I Ω' ar' → Option ((objAt p a).obj _⦋e⦌) := fun a e t =>
    if h : ∃ z, t.eval s opAll = some ⟨a, op ⦋e⦌, z⟩ then some h.choose else none
  have hsec : ∀ (a : K _⦋0⦌) (e : ℕ) (z : (objAt p a).obj _⦋e⦌), z ∈ (A a).obj (op ⦋e⦌) →
      ∃ t, ev a e t = some z := by
    rintro a e z ⟨t, ht⟩
    have h : ∃ z, t.eval s opAll = some ⟨a, op ⦋e⦌, z⟩ := ⟨z, ht⟩
    refine ⟨t, (dif_pos h).trans (congrArg some ?_)⟩
    exact (eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1
      (Option.some_injective _ (ht.symm.trans h.choose_spec))).2)).2).symm
  choose Z hZ ι hinj hrange using fun a => exists_mem_bound (A a) (ev a) (hsec a) (hKan a)
  let F : Family p := ⟨Z, ι⟩
  have himage : ∀ x : Element p, x ∈ F.image ↔ x ∈ T := fun ⟨a, e, z⟩ => by
    change z ∈ Set.range ((ι a).hom.app e) ↔ _
    rw [hrange]
    rfl
  refine ⟨F, isClosed_of_mapsTo hinj fun n σ i j d w e f z => ?_, hZ, hinj,
    fun i => (himage _).2 ⟨.seed i, rfl⟩,
    fun o x hx y hy => (himage _).2 (mem_values (o := Sum.inl o) (fun r => (himage _).1 (hx r)) hy)⟩
  have hz : (⟨vert σ i, e, (ι (vert σ i)).hom.app e z⟩ : Element p) ∈ T :=
    (himage _).1 ⟨z, rfl⟩
  refine (himage ⟨vert σ j, e, _⟩).2 (hB (.inl ⟨n, σ, i, j, d, w, e, f⟩) (fun _ => ⟨_, e, _⟩)
    (fun _ => hz) _ ?_)
  have h : ∃ z' : (objAt p (vert σ i)).obj.obj e,
      (⟨vert σ i, e, (ι (vert σ i)).hom.app e z⟩ : Element p) = ⟨vert σ i, e, z'⟩ := ⟨_, rfl⟩
  refine (dif_pos h).trans ?_
  rw [← eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 h.choose_spec).2)).2]

end CoherentNerve.Subdiagram

end
