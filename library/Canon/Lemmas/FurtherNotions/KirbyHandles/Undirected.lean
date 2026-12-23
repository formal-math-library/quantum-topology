/-
The classes of framed tangles that an undotted tangle draws.
-/
import Canon.Lemmas.FurtherNotions.KirbyHandles.Bundles
import Canon.Lemmas.FurtherNotions.KirbyHandles.UndottedValue
import Canon.Lemmas.StatementNotions.RelativeCobordism.Directions
import Canon.Lemmas.StatementNotions.RelativeCobordism.DrawnClasses
import Canon.Lemmas.StatementNotions.RelativeCobordism.DrawnValue
import Canon.Lemmas.StatementNotions.RelativeCobordism.Drawn
import Canon.Lemmas.StatementNotions.RelativeCobordism.SelfDual

/-!
# Framed tangles without their directions

An undotted tangle draws the classes of framed tangles that one of its diagrams draws, for any
directions of the strands.  Every class is drawn by exactly one undotted tangle: the ribbon category
presented by crossings, cups and caps has a functor to undotted tangles, since a strand without a
direction is its own dual and its curls on the two sides agree.  All classes drawn by one undotted
tangle have the same framing, and words with the same picture are drawn by one undotted tangle.

## Main definitions

* `FurtherNotions.KirbyHandles.Undotted.DrawsClass`: an undotted tangle draws a class of framed tangles.

## Main results

* `FurtherNotions.KirbyHandles.Undotted.exists_drawsClass`: every class is drawn.
* `FurtherNotions.KirbyHandles.Undotted.DrawsClass.eq`: only one undotted tangle draws a class.
* `FurtherNotions.KirbyHandles.Undotted.DrawsClass.hasSameFraming`: the classes drawn by one undotted
  tangle have the same framing.
-/

open CategoryTheory MonoidalCategory Autonomous Autonomous.WordCat
open CategoryTheory.PROB (Word Congr)
open CategoryTheory.PROB.Presented (homMk homMk_sound associator_eq leftUnitor_eq rightUnitor_eq)
open TangleB (RibbonCat FT FramedHom)
open TangleB.RibbonCat (ofList)
open Kirby StatementNotions

noncomputable section

namespace FurtherNotions.KirbyHandles.Undotted

attribute [local instance] pairing

/-! ### The functor which forgets directions -/

/-- The functor from the presented ribbon category which forgets the directions. -/
abbrev undirected : RibbonCat ⥤ Undotted :=
  SelfDual.functor curlRight_eq_curlLeft

/-- A word without its directions is the row of its ends. -/
theorem undirected_obj (v : List Bool) : undirected.obj (ofList v) = bundle v.length := by
  induction v with
  | nil => rfl
  | cons s v ih =>
    change bundle 1 ⊗ undirected.obj (ofList v) = _
    rw [ih]
    exact congrArg PROB.Presented.mk (Nat.add_comm 1 v.length)

/-- The comparison of the strands of a concatenation with those of its parts is an equality. -/
theorem appIso_bundle (v w : List Bool) :
    ∃ h, appIso (fun _ : Bool => bundle 1) v w = eqToIso h := by
  induction v with
  | nil => exact ⟨(congrArg PROB.Presented.mk (Nat.zero_add _)).symm, rfl⟩
  | cons s v ih =>
    obtain ⟨h, e⟩ := ih
    rw [appIso_cons, e]
    refine ⟨?_, ?_⟩
    · exact (congrArg (bundle 1 ⊗ ·) h).trans
        (congrArg PROB.Presented.mk (Nat.add_assoc _ _ _)).symm
    · ext
      rw [Iso.trans_hom, whiskerLeftIso_hom, eqToIso.hom, whiskerLeft_eqToHom]
      exact eqToHom_trans _ (congrArg PROB.Presented.mk (Nat.add_assoc _ _ _)).symm

/-- Comparisons of strands only rename the rows of ends. -/
theorem appIso_conj_heq (v w v' w' : List Bool)
    (f : listObj (fun _ : Bool => bundle 1) v ⊗ listObj (fun _ : Bool => bundle 1) w ⟶
      listObj (fun _ : Bool => bundle 1) v' ⊗ listObj (fun _ : Bool => bundle 1) w') :
    HEq ((appIso (fun _ : Bool => bundle 1) v w).hom ≫ f ≫
      (appIso (fun _ : Bool => bundle 1) v' w').inv) f := by
  obtain ⟨h₁, e₁⟩ := appIso_bundle v w
  obtain ⟨h₂, e₂⟩ := appIso_bundle v' w'
  rw [e₁, e₂, eqToIso.hom, eqToIso.inv]
  exact (eqToHom_comp_heq_iff _ _ _).2 ((comp_eqToHom_heq_iff _ _ _).2 HEq.rfl)

/-! ### The undotted tangle of a diagram -/

/-- The undotted tangle of a diagram of a Kirby tangle: a dotted unknot becomes an undotted circle
round the same strands. -/
def undot : {a b : ℕ} → KirbyDiagram a b → (bundle a ⟶ bundle b)
  | _, _, .id a => 𝟙 (bundle a)
  | _, _, .comp f g => undot f ≫ undot g
  | _, _, .tensor f g => (undot f ⊗ₘ undot g)
  | _, _, .crossing a b => (β_ (bundle a) (bundle b)).hom
  | _, _, .crossingInv a b => (β_ (bundle a) (bundle b)).inv
  | _, _, .cup => cupOne
  | _, _, .cap => capOne
  | _, _, .ring n => LinkedFamily.ringLeft (bundle 1) (bundle n)

/-- The undotted tangle of the diagram of a word is the class of the word. -/
theorem undot_diagram {a b : ℕ} (f : Word Turn a b) : undot (diagram f) = homMk f := by
  induction f with
  | op g => cases g <;> rfl
  | id a => rfl
  | comp f g hf hg => exact congrArg₂ (· ≫ ·) hf hg
  | tensor f g hf hg => exact congrArg₂ (· ⊗ₘ ·) hf hg
  | braid a b => rfl
  | braidInv a b => rfl

/-- Vertical strands between equal rows of ends are an identity. -/
theorem undot_strands {a b : ℕ} (h : a = b) :
    undot (KirbyDiagram.strands h) = eqToHom (congrArg PROB.Presented.mk h) := by
  subst h
  rfl

/-- An undotted circle round some strands, drawn on their left. -/
theorem undot_meridianCircle (n : ℕ) :
    undot (KirbyDiagram.meridianCircle n) = LinkedFamily.ringLeft (bundle 1) (bundle n) := by
  simp only [LinkedFamily.ringLeft, monoidalComp, MonoidalCoherence.iso]
  simp only [KirbyDiagram.meridianCircle, undot, undot_strands]
  simp only [LinkedFamily.clasp, tensorHom_id, id_tensorHom, associator_eq, leftUnitor_eq,
    Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv, Iso.refl_hom, whiskerRightIso_hom,
    Category.assoc, Category.id_comp, Category.comp_id, id_whiskerRight, ← minima_one, ← maxima_one]
  rfl

/-- A class that a diagram draws is, without its directions, the undotted tangle of the diagram. -/
theorem exists_undirected_heq {a b : ℕ} {D : KirbyDiagram a b} {v w : FT} {F : v ⟶ w}
    (h : StatementNotions.DrawsClass D F) :
    ∃ f : ofList v ⟶ ofList w, FT.classFunctor.map f = F ∧ List.length v = a ∧
      List.length w = b ∧ HEq (undirected.map f) (undot D) := by
  have hμ : ∀ {u v u' v' : List Bool} (f : ofList u ⟶ ofList v) (g : ofList u' ⟶ ofList v'),
      HEq (undirected.map (f ⊗ₘ g)) (undirected.map f ⊗ₘ undirected.map g) := fun f g => by
    rw [Functor.Monoidal.map_tensor]
    exact appIso_conj_heq _ _ _ _ _
  have hβ : ∀ v w : List Bool, HEq (undirected.map (β_ (ofList v) (ofList w)).hom)
      (β_ (bundle v.length) (bundle w.length)).hom := fun v w => by
    rw [← undirected_obj v, ← undirected_obj w, Functor.map_braiding]
    exact appIso_conj_heq _ _ _ _ _
  induction h with
  | id v =>
    refine ⟨𝟙 _, FT.classFunctor.map_id _, rfl, rfl, ?_⟩
    rw [CategoryTheory.Functor.map_id, undirected_obj]
    rfl
  | comp _ _ ihF ihG =>
    obtain ⟨f, rfl, rfl, rfl, hx⟩ := ihF
    obtain ⟨g, rfl, hb, rfl, hy⟩ := ihG
    refine ⟨f ≫ g, FT.classFunctor.map_comp f g, rfl, rfl, ?_⟩
    rw [Functor.map_comp]
    exact heq_comp (undirected_obj _) (undirected_obj _) (undirected_obj _) hx hy
  | tensor _ _ ihF ihG =>
    obtain ⟨f, rfl, rfl, rfl, hx⟩ := ihF
    obtain ⟨g, rfl, rfl, rfl, hy⟩ := ihG
    have key : ∀ {A A' B B' V V' W W' : Undotted} {f : A ⟶ B} {f' : A' ⟶ B'} {g : V ⟶ W}
        {g' : V' ⟶ W'}, A = A' → B = B' → V = V' → W = W' → HEq f f' → HEq g g' →
        HEq (f ⊗ₘ g) (f' ⊗ₘ g') := by
      rintro _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl ⟨⟩ ⟨⟩
      rfl
    exact ⟨f ⊗ₘ g, FT.classFunctor_map_tensorHom f g, List.length_append, List.length_append,
      (hμ f g).trans (key (undirected_obj _) (undirected_obj _) (undirected_obj _)
        (undirected_obj _) hx hy)⟩
  | crossing v w =>
    exact ⟨(β_ (ofList v) (ofList w)).hom, FT.classFunctor_map_braiding_hom v w, List.length_append,
      List.length_append, hβ v w⟩
  | crossingInv v w =>
    have key : ∀ {A A' B B' : Undotted} {e : A ≅ B} {e' : A' ≅ B'}, A = A' → B = B' →
        HEq e.hom e'.hom → HEq e.inv e'.inv := by
      rintro _ _ _ _ e e' rfl rfl h
      rw [Iso.ext (eq_of_heq h)]
    refine ⟨(β_ (ofList v) (ofList w)).inv, ?_, List.length_append, List.length_append,
      key (e := undirected.mapIso (β_ (ofList v) (ofList w))) ?_ ?_ (hβ v w)⟩
    · exact congrArg Iso.inv (a₁ := FT.classFunctor.mapIso (β_ (ofList v) (ofList w)))
        (a₂ := β_ (FT.of v) (FT.of w)) (Iso.ext (FT.classFunctor_map_braiding_hom v w))
    · exact (undirected_obj (v ++ w)).trans (congrArg PROB.Presented.mk List.length_append)
    · exact (undirected_obj (w ++ v)).trans (congrArg PROB.Presented.mk List.length_append)
  | cup s =>
    refine ⟨RibbonCat.cup s, FT.classFunctor_map_cup s, rfl, rfl,
      (heq_of_eq (SelfDual.map_cup (bundle 1) s)).trans ?_⟩
    rw [rightUnitor_eq, eqToIso.inv, whiskerLeft_eqToHom, undot, ← minima_one]
    exact (comp_eqToHom_heq_iff _ _ _).2 HEq.rfl
  | cap s =>
    refine ⟨RibbonCat.cap s, FT.classFunctor_map_cap s, rfl, rfl,
      (heq_of_eq (SelfDual.map_cap (bundle 1) s)).trans ?_⟩
    rw [rightUnitor_eq, eqToIso.hom, whiskerLeft_eqToHom, undot, ← maxima_one]
    exact (eqToHom_comp_heq_iff _ _ _).2 HEq.rfl
  | ring _ ih => rwa [undot_meridianCircle] at ih

/-! ### Drawn classes -/

/-- The undotted tangle `T` draws the class `F` of framed tangles: one of its diagrams does, with
some directions of the strands. -/
def DrawsClass {A B : Undotted} (T : A ⟶ B) {v w : FT} (F : v ⟶ w) : Prop :=
  ∃ f : Word Turn A.rank B.rank, homMk f = T ∧ StatementNotions.DrawsClass (diagram f) F

variable {A B A' B' : Undotted} {T : A ⟶ B} {u v w v' w' : FT} {F : v ⟶ w}

/-- Every undotted tangle draws some class. -/
theorem exists_drawsClass_of (T : A ⟶ B) : ∃ (v w : FT) (F : v ⟶ w), DrawsClass T F := by
  obtain ⟨f, rfl⟩ := PROB.Presented.homMk_surjective T
  obtain ⟨v, w, F, h⟩ := exists_drawsBetween (diagram f)
  exact ⟨FT.of v, FT.of w, F, f, rfl, h⟩

namespace DrawsClass

/-- The words of a drawn class have the lengths of the rows of ends. -/
theorem length_eq (h : DrawsClass T F) :
    List.length (α := Bool) v = A.rank ∧ List.length (α := Bool) w = B.rank := by
  obtain ⟨f, -, h⟩ := h
  obtain ⟨-, -, h₁, h₂, -⟩ := exists_undirected_heq h
  exact ⟨h₁, h₂⟩

/-- **Only one undotted tangle draws a class.** -/
theorem eq {T' : A ⟶ B} (h : DrawsClass T F) (h' : DrawsClass T' F) : T = T' := by
  obtain ⟨f, rfl, h⟩ := h
  obtain ⟨f', rfl, h'⟩ := h'
  obtain ⟨r, rfl, -, -, hr⟩ := exists_undirected_heq h
  obtain ⟨r', e, -, -, hr'⟩ := exists_undirected_heq h'
  obtain rfl := FT.classFunctor_map_injective e
  rw [undot_diagram] at hr hr'
  exact eq_of_heq (hr.symm.trans hr')

/-- Vertical strands. -/
theorem id (v : List Bool) : DrawsClass (𝟙 (bundle v.length)) (𝟙 (FT.of v)) :=
  ⟨.id _, rfl, .id v⟩

/-- Composites. -/
theorem comp {V : Undotted} {T' : B ⟶ V} {G : w ⟶ u} (h : DrawsClass T F)
    (h' : DrawsClass T' G) : DrawsClass (T ≫ T') (F ≫ G) := by
  obtain ⟨f, rfl, h⟩ := h
  obtain ⟨f', rfl, h'⟩ := h'
  exact ⟨f.comp f', rfl, h.comp h'⟩

/-- Juxtapositions. -/
theorem tensor {T' : A' ⟶ B'} {G : v' ⟶ w'} (h : DrawsClass T F) (h' : DrawsClass T' G) :
    DrawsClass (T ⊗ₘ T') (F ⊗ₘ G) := by
  obtain ⟨f, rfl, h⟩ := h
  obtain ⟨f', rfl, h'⟩ := h'
  exact ⟨f.tensor f', rfl, h.tensor h'⟩

/-- Strands on the left. -/
theorem whiskerLeft (h : DrawsClass T F) (v : List Bool) :
    DrawsClass (bundle v.length ◁ T) (FT.of v ◁ F) := by
  rw [← id_tensorHom, ← id_tensorHom]
  exact (id v).tensor h

/-- Strands on the right. -/
theorem whiskerRight (h : DrawsClass T F) (v : List Bool) :
    DrawsClass (T ▷ bundle v.length) (F ▷ FT.of v) := by
  rw [← tensorHom_id, ← tensorHom_id]
  exact h.tensor (id v)

/-- Crossings of bundles. -/
theorem braiding_hom (v w : List Bool) :
    DrawsClass (β_ (bundle v.length) (bundle w.length)).hom (β_ (FT.of v) (FT.of w)).hom :=
  ⟨.braid _ _, rfl, .crossing v w⟩

/-- Opposite crossings of bundles. -/
theorem braiding_inv (v w : List Bool) :
    DrawsClass (β_ (bundle v.length) (bundle w.length)).inv (β_ (FT.of v) (FT.of w)).inv :=
  ⟨.braidInv _ _, rfl, .crossingInv v w⟩

/-- Minima. -/
theorem cup (s : Bool) : DrawsClass cupOne (FramedHom.cup s : FT.of [] ⟶ FT.of [s, !s]) :=
  ⟨.op .cup, rfl, .cup s⟩

/-- Maxima. -/
theorem cap (s : Bool) : DrawsClass capOne (FramedHom.cap s : FT.of [!s, s] ⟶ FT.of []) :=
  ⟨.op .cap, rfl, .cap s⟩

/-- The lower word may be replaced by an equal one. -/
theorem eqToHom_comp {v' : FT} (h : DrawsClass T F) (e : v' = v) :
    DrawsClass T (eqToHom e ≫ F) := by
  subst e
  rwa [eqToHom_refl, Category.id_comp]

/-- The upper word may be replaced by an equal one. -/
theorem comp_eqToHom {w' : FT} (h : DrawsClass T F) (e : w = w') :
    DrawsClass T (F ≫ eqToHom e) := by
  subst e
  rwa [eqToHom_refl, Category.comp_id]

end DrawsClass

/-- What a diagram draws is drawn by its undotted tangle. -/
theorem drawsClass_undot {a b : ℕ} {D : KirbyDiagram a b} (h : StatementNotions.DrawsClass D F) :
    DrawsClass (undot D) F := by
  induction h with
  | id v => exact .id v
  | comp _ _ h h' => exact h.comp h'
  | tensor _ _ h h' => exact h.tensor h'
  | crossing v w => exact .braiding_hom v w
  | crossingInv v w => exact .braiding_inv v w
  | cup s => exact .cup s
  | cap s => exact .cap s
  | ring _ h => rwa [undot_meridianCircle] at h

/-- **Every class of framed tangles is drawn by an undotted tangle.** -/
theorem exists_drawsClass {v w : List Bool} (F : FT.of v ⟶ FT.of w) :
    ∃ T : bundle v.length ⟶ bundle w.length, DrawsClass T F := by
  obtain ⟨f, rfl⟩ := FT.exists_classFunctor_map_eq (v := ofList v) (w := ofList w) F
  obtain ⟨a, b, D, rfl, rfl, hD⟩ := KirbyReading.exists_draws f
  exact ⟨undot D, drawsClass_undot hD⟩

/-! ### The classes drawn by one undotted tangle -/

/-- **Classes drawn by one undotted tangle have the same framing.** -/
theorem DrawsClass.hasSameFraming {F' : v' ⟶ w'} (h : DrawsClass T F) (h' : DrawsClass T F') :
    FramedHom.HasSameFraming F F' := by
  let r : HomRel RibbonCat := fun _ _ _ _ => False
  obtain ⟨f, rfl, h⟩ := h
  obtain ⟨f', e, h'⟩ := h'
  have hF := h.mem_value (r := r)
  rw [← value_diagram_eq (StrandCategory.curlRight_eq_curlLeft (RibbonCat.curl_strand r))
    (PROB.Presented.homMk_eq_iff.1 e)] at hF
  obtain ⟨v'', w'', F'', h'', e''⟩ := drawsValue (diagram f') _ hF
  obtain rfl : v'' = v := congrArg Comma.left e''
  obtain rfl : w'' = w := congrArg Comma.right e''
  have e₁ := MonoidalQuotient.eq_of_functor_map_eq (r := r) (fun _ _ _ _ h => h)
    (Arrow.mk_injective _ _ e'')
  obtain rfl : F'' = F := (FT.classFunctor_map_wordFunctor_map F'').symm.trans
    ((congrArg FT.classFunctor.map e₁).trans (FT.classFunctor_map_wordFunctor_map F))
  exact h''.hasSameFraming h'

/-! ### Words with the same picture -/

/-- Two generators with the same picture are drawn by one undotted tangle. -/
theorem exists_drawsClass_piece (p : Skein.Biangle.Piece) :
    ∃ (A B : Undotted) (T : A ⟶ B), ∀ g : Gen RibbonCat.sig, Skein.Biangle.ofGen true g = p →
      DrawsClass T (FT.classFunctor.map (RibbonCat.proj.map (genHom g))) := by
  have e : ∀ s t : Bool, β_ (FT.of [s]) (FT.of [t]) = FT.classFunctor.mapIso (RibbonCat.X s t) :=
    fun s t => Iso.ext ((FT.classFunctor_map_braiding_hom [s] [t]).symm.trans
      (congrArg (fun i : RibbonCat.pt s ⊗ RibbonCat.pt t ≅ RibbonCat.pt t ⊗ RibbonCat.pt s =>
        FT.classFunctor.map i.hom) (RibbonCat.braiding_pt_pt s t)))
  cases p with
  | returnLeft =>
    refine ⟨_, _, capOne, ?_⟩
    rintro (⟨_ | _, s, t⟩ | s | s) h
    · cases h
    · cases h
    · cases h
    · exact (FT.classFunctor_map_cap s).symm ▸ DrawsClass.cap s
  | returnRight =>
    refine ⟨_, _, cupOne, ?_⟩
    rintro (⟨_ | _, s, t⟩ | s | s) h
    · cases h
    · cases h
    · exact (FT.classFunctor_map_cup s).symm ▸ DrawsClass.cup s
    · cases h
  | cross =>
    refine ⟨_, _, (β_ (bundle 1) (bundle 1)).hom, ?_⟩
    rintro (⟨_ | _, s, t⟩ | s | s) h
    · cases h
    · have h := DrawsClass.braiding_hom [s] [t]
      rwa [e] at h
    · cases h
    · cases h
  | crossInv =>
    refine ⟨_, _, (β_ (bundle 1) (bundle 1)).inv, ?_⟩
    rintro (⟨_ | _, s, t⟩ | s | s) h
    · have h := DrawsClass.braiding_inv [t] [s]
      rwa [e] at h
    · cases h
    · cases h
    · cases h

/-- A generator between vertical strands. -/
theorem DrawsClass.slab {g : Gen RibbonCat.sig}
    (h : DrawsClass T (FT.classFunctor.map (RibbonCat.proj.map (genHom g)))) (L R : List Bool)
    (hp : IsPath (L ++ (g.dom ++ R)) [⟨L, g, R⟩] (L ++ (g.cod ++ R))) :
    DrawsClass (bundle L.length ◁ T ▷ bundle R.length)
      (FT.classFunctor.map (RibbonCat.ofWord [⟨L, g, R⟩] hp)) := by
  have h' := (h.whiskerRight R).whiskerLeft L
  have e := FT.classFunctor_map_whiskerLeft (ofList L) (RibbonCat.proj.map (genHom g) ▷ ofList R)
  rw [FT.classFunctor_map_whiskerRight] at e
  rw [RibbonCat.ofWord_singleton]
  exact e ▸ h'

/-- A slab below a word. -/
theorem DrawsClass.cons {V : Undotted} {T' : B ⟶ V} {x : Slab RibbonCat.sig}
    {W : List (Slab RibbonCat.sig)} {u : List Bool} (hp : IsPath x.tgt W u)
    (h : DrawsClass T (FT.classFunctor.map
      (RibbonCat.ofWord [x] (⟨rfl, rfl⟩ : IsPath x.src [x] x.tgt))))
    (h' : DrawsClass T' (FT.classFunctor.map (RibbonCat.ofWord W hp))) :
    DrawsClass (T ≫ T') (FT.classFunctor.map
      (RibbonCat.ofWord (x :: W) (⟨rfl, hp⟩ : IsPath x.src (x :: W) u))) :=
  (congrArg (DrawsClass (T ≫ T')) (FT.classFunctor.map_comp
    (RibbonCat.ofWord [x] (⟨rfl, rfl⟩ : IsPath x.src [x] x.tgt)) (RibbonCat.ofWord W hp))).mpr
      (h.comp h')

/-- Words with the same picture are drawn by one undotted tangle. -/
theorem exists_drawsClass_ofWord : ∀ (W W' : List (Slab RibbonCat.sig)) {v w v' w' : List Bool}
    (h : IsPath v W w) (h' : IsPath v' W' w'), v.length = v'.length →
    Skein.Biangle.ofSlabs true W = Skein.Biangle.ofSlabs true W' →
    ∃ (A B : Undotted) (T : A ⟶ B),
      DrawsClass T (FT.classFunctor.map (RibbonCat.ofWord W h)) ∧
        DrawsClass T (FT.classFunctor.map (RibbonCat.ofWord W' h'))
  | [], [], v, w, v', w', h, h', hl, _ => by
    obtain rfl : v = w := h
    obtain rfl : v' = w' := h'
    refine ⟨_, _, 𝟙 (bundle v.length), ?_, ?_⟩
    · exact (FT.classFunctor.map_id (ofList v)).symm ▸ DrawsClass.id v
    · exact hl ▸ (FT.classFunctor.map_id (ofList v')).symm ▸ DrawsClass.id v'
  | [], _ :: _, _, _, _, _, _, _, _, e => by simp at e
  | _ :: _, [], _, _, _, _, _, _, _, e => by simp at e
  | ⟨L, g, R⟩ :: W, ⟨L', g', R'⟩ :: W', v, w, v', w', h, h', hl, e => by
    obtain ⟨rfl, h2⟩ := h
    obtain ⟨rfl, h2'⟩ := h'
    rw [Skein.Biangle.ofSlabs_cons, Skein.Biangle.ofSlabs_cons, List.cons.injEq] at e
    obtain ⟨e1, e2⟩ := e
    have eL : L.length = L'.length := congrArg Skein.Biangle.Slice.below e1
    obtain ⟨A, B, T, hT⟩ := exists_drawsClass_piece (Skein.Biangle.ofGen true g)
    have hg := hT g rfl
    have hg' := hT g' (congrArg Skein.Biangle.Slice.piece e1).symm
    have d1 : g.dom.length = g'.dom.length := hg.length_eq.1.trans hg'.length_eq.1.symm
    have d2 : g.cod.length = g'.cod.length := hg.length_eq.2.trans hg'.length_eq.2.symm
    have eR : R.length = R'.length := by
      simp only [Slab.src, List.length_append] at hl
      omega
    have ht : (Slab.mk L g R).tgt.length = (Slab.mk L' g' R').tgt.length := by
      simp only [Slab.tgt, List.length_append]
      omega
    obtain ⟨A', B', T', hW, hW'⟩ := exists_drawsClass_ofWord W W' h2 h2' ht e2
    have hs := hg.slab L R ⟨rfl, rfl⟩
    have hs' := hg'.slab L' R' ⟨rfl, rfl⟩
    rw [← eL, ← eR] at hs'
    obtain rfl : bundle L.length ⊗ B ⊗ bundle R.length = A' :=
      PROB.Presented.ext (hs.length_eq.2.symm.trans hW.length_eq.1)
    exact ⟨_, _, _, hs.cons h2 hW, hs'.cons h2' hW'⟩

end FurtherNotions.KirbyHandles.Undotted

end
