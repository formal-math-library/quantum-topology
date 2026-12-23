/-
Two 2-representations of skew Howe type have isomorphic functors on 1-morphisms.
-/
import Canon.Lemmas.FoamCategories.Sl2.SkewHoweWords
import Mathlib.CategoryTheory.Idempotents.FunctorExtension
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# The foamation values determine a skew Howe 2-representation

`FoamCat.Sl2.HasFoamationValues` prescribes the images of the generating diagrams through
isomorphisms of the images of words with ladders.  As every diagram is a composite of generators
written beside words, two 2-representations with these values agree on the words, hence, being
additive, on formal sums and on idempotents.

* `FurtherTheory.SkewHowe.WordValues`: the values on words of a family of functors.
* `FurtherTheory.SkewHowe.exists_wordValues`: a 2-functor with given images of words and generating
  diagrams has them.
* `FurtherTheory.SkewHowe.val_eq_val`: they determine every 2-morphism between words.
* `FurtherTheory.SkewHowe.nonempty_homImage_iso_of_values`: two 2-functors with the values of the
  foamation for the same sum of labels have isomorphic functors on 1-morphisms.
-/

open CategoryTheory Bicategory PresentedBicategory Idempotents
open FoamCat FoamCat.Sl2

noncomputable section

namespace FurtherTheory.SkewHowe

variable {m : ℕ}

/-- The weights of `sl_m`. -/
abbrev Wt (m : ℕ) : Type := Fin (m - 1) → ℤ

/-- A word in the `E_i` and the `F_i`. -/
abbrev Word (m : ℕ) : Type := List (KacMoody.Letter (Fin (m - 1)))

/-- The degrees of the generating diagrams. -/
abbrev uDeg (m : ℕ) : UGen m → ℤ :=
  KacMoody.Gen.deg (QuantumGroup.glCartan m) (slCoroot m)
    (KacMoody.leftDeg (QuantumGroup.glCartan m) (slCoroot m))

/-- The combinations of diagrams from one word to another. -/
abbrev uCells (lam : Wt m) (x y : Word m) : Submodule ℤ (SlCell m) :=
  cells ℤ (KacMoody.act (slRoot m)) (KacMoody.Gen.reg KacMoody.leftReg)
    (KacMoody.Gen.dom KacMoody.leftDom) (KacMoody.Gen.cod KacMoody.leftCod) lam x y

section Diagrams

/-- Two 2-morphisms of `U̇` with one representative are equal. -/
theorem eq_of_rep {a b : CategorifiedSl ℤ m} {P Q : Karoubi (a ⟶ b)} {η θ : P ⟶ Q}
    {γ : SlCell m} (h : Rep η.f fun _ _ => γ) (h' : Rep θ.f fun _ _ => γ) :
    η = θ :=
  Karoubi.hom_ext _ _ (h.ext h' fun _ _ => rfl)

/-- Constant representatives compose through one summand. -/
theorem rep_comp_one_summand {a b : FormalSums (Shifted (UDiagrams m))} {M N K : a ⟶ b}
    {A : M ⟶ N} {B : N ⟶ K} {γ δ : SlCell m} (hA : Rep A fun _ _ => γ)
    (hB : Rep B fun _ _ => δ) [Subsingleton N.ι] (n : N.ι) : Rep (A ≫ B) fun _ _ => γ * δ :=
  fun i j => by
    obtain ⟨_, e⟩ := hA.comp hB i j
    exact ⟨mul_mem_cells (hA.mem_cells i n) (hB.mem_cells n j),
      e.trans (cell_congr (Fintype.sum_subsingleton _ n))⟩

/-- A multiple of a constant representative. -/
theorem rep_zsmul {a b : FormalSums (Shifted (UDiagrams m))} {M N : a ⟶ b} {A : M ⟶ N}
    {γ : SlCell m} (h : Rep A fun _ _ => γ) (r : ℤ) : Rep (r • A) fun _ _ => r • γ :=
  fun i j => by
    obtain ⟨hm, e⟩ := h i j
    exact ⟨Submodule.smul_mem _ _ hm, (congrArg (r • ·) e).trans (cell_smul _ _).symm⟩

/-- The identity of a sum of one summand is represented by the empty diagram. -/
theorem rep_id_one {a b : FormalSums (Shifted (UDiagrams m))} (M : a ⟶ b) [Subsingleton M.ι] :
    Rep (𝟙 M) fun _ _ => (1 : SlCell m) := fun i j => by
  obtain ⟨hm, e⟩ := rep_id M i j
  have e1 : oneMat (A := SlCell m) id i j = 1 := if_pos (Subsingleton.elim _ _)
  exact ⟨e1 ▸ hm, e.trans (cell_congr e1)⟩

/-- The horizontal composite of matrices is their product. -/
theorem hcomp₂_matCompMap {a b c : FormalSums (Shifted (UDiagrams m))} {M M' : a ⟶ b}
    {K K' : b ⟶ c} (A : M ⟶ M') (B : K ⟶ K') : hcomp₂ A B = matCompMap A B := by
  change matCompMap A (𝟙 K) ≫ matCompMap (𝟙 M') B = _
  erw [← matCompMap_comp]
  rw [Category.comp_id, Category.id_comp]

variable {lam mu nu : Wt m} {x y z : Word m} {s t r : ℤ}
  {hx : wordAct (KacMoody.act (slRoot m)) x lam = mu}
  {hy : wordAct (KacMoody.act (slRoot m)) y lam = mu}
  {hz : wordAct (KacMoody.act (slRoot m)) z lam = mu}

variable (hx hy) in
/-- The 2-morphism of a combination of diagrams between two shifted words. -/
abbrev wordDiagram (γ : SlCell m) (s t : ℤ) :
    UdotSl.word x lam mu hx s ⟶ UdotSl.word y lam mu hy t :=
  UdotSl.diagram γ _ _

/-- A homogeneous combination of diagrams represents its 2-morphism. -/
theorem rep_wordDiagram {γ : SlCell m} (hγ : γ ∈ uCells lam x y)
    (hd : γ ∈ PreCell.homogeneousPart ℤ (uDeg m) (s - t)) :
    Rep (wordDiagram hx hy γ s t).f fun _ _ => γ := by
  rw [diagram_f _ rfl rfl]
  exact rep_slMatrix_word hγ hd

/-- The identity of a word is represented by the empty diagram. -/
theorem rep_id_word : Rep (UdotSl.word x lam mu hx s).p fun _ _ => (1 : SlCell m) :=
  haveI : Subsingleton (UdotSl.word x lam mu hx s).X.ι := inferInstanceAs (Subsingleton PUnit)
  rep_id_one (UdotSl.word x lam mu hx s).X

/-- A 2-morphism between words is the class of a homogeneous combination of diagrams. -/
theorem exists_rep_word (η : UdotSl.word x lam mu hx s ⟶ UdotSl.word y lam mu hy t) :
    ∃ γ, γ ∈ uCells lam x y ∧ γ ∈ PreCell.homogeneousPart ℤ (uDeg m) (s - t) ∧
      Rep η.f fun _ _ => γ := by
  obtain ⟨γ, hc, hd, e⟩ := exists_homogeneous (η.f PUnit.unit PUnit.unit).2
  exact ⟨γ, hc, hd, fun _ _ => ⟨hc, e.symm⟩⟩

/-- The product of diagrams is their composite. -/
theorem wordDiagram_mul {γ δ : SlCell m} (hγ : γ ∈ uCells lam x y) (hδ : δ ∈ uCells lam y z)
    (hdγ : γ ∈ PreCell.homogeneousPart ℤ (uDeg m) (s - t))
    (hdδ : δ ∈ PreCell.homogeneousPart ℤ (uDeg m) (t - r)) :
    wordDiagram hx hz (γ * δ) s r = wordDiagram hx hy γ s t ≫ wordDiagram hy hz δ t r := by
  have : Subsingleton (UdotSl.word y lam mu hy t).X.ι := inferInstanceAs (Subsingleton PUnit)
  exact eq_of_rep (rep_wordDiagram (mul_mem_cells hγ hδ)
    (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart hdγ hdδ) (by ring)))
    (rep_comp_one_summand (rep_wordDiagram hγ hdγ) (rep_wordDiagram hδ hdδ) PUnit.unit)

end Diagrams

section Splitting

variable {lam mu nu : Wt m} {x y w v w' v' : Word m} {s t q : ℤ}
  (hw : wordAct (KacMoody.act (slRoot m)) w lam = mu)
  (hv : wordAct (KacMoody.act (slRoot m)) v mu = nu)

/-- A concatenated word as the composite of the two words. -/
abbrev split (s t : ℤ) :
    UdotSl.word (v ++ w) lam nu (wordAct_append_of_eq hw hv) (s + t) ⟶
      UdotSl.word w lam mu hw s ≫ UdotSl.word v mu nu hv t :=
  UdotSl.diagram 1 _ _

/-- The composite of two words as the concatenated word. -/
abbrev join (s t : ℤ) :
    UdotSl.word w lam mu hw s ≫ UdotSl.word v mu nu hv t ⟶
      UdotSl.word (v ++ w) lam nu (wordAct_append_of_eq hw hv) (s + t) :=
  UdotSl.diagram 1 _ _

/-- The two directions are represented by the empty diagram. -/
theorem rep_split_join (s t : ℤ) :
    Rep (split hw hv s t).f (fun _ _ => (1 : SlCell m)) ∧
      Rep (join hw hv s t).f fun _ _ => (1 : SlCell m) := by
  constructor
  · rw [diagram_f _ rfl (hcomp₂_id _ _)]
    exact rep_slMatrix fun _ _ => ⟨one_mem_cells_of_eq _ rfl,
      mem_homogeneousPart_of_eq one_mem_homogeneousPart (sub_self _).symm⟩
  · rw [diagram_f _ (hcomp₂_id _ _) rfl]
    exact rep_slMatrix fun _ _ => ⟨one_mem_cells_of_eq _ rfl,
      mem_homogeneousPart_of_eq one_mem_homogeneousPart (sub_self _).symm⟩

/-- The composite of two words is isomorphic to the concatenated word. -/
def splitIso (s t : ℤ) :
    UdotSl.word (v ++ w) lam nu (wordAct_append_of_eq hw hv) (s + t) ≅
      UdotSl.word w lam mu hw s ≫ UdotSl.word v mu nu hv t where
  hom := split hw hv s t
  inv := join hw hv s t
  hom_inv_id := by
    have : Subsingleton (UdotSl.word w lam mu hw s ≫ UdotSl.word v mu nu hv t).X.ι :=
      inferInstanceAs (Subsingleton (PUnit × PUnit))
    exact eq_of_rep (rep_comp_one_summand (rep_split_join hw hv s t).1
      (rep_split_join hw hv s t).2 (PUnit.unit, PUnit.unit)) (by rw [one_mul]; exact rep_id_word)
  inv_hom_id := by
    have : Subsingleton (UdotSl.word (v ++ w) lam nu (wordAct_append_of_eq hw hv) (s + t)).X.ι :=
      inferInstanceAs (Subsingleton PUnit)
    have : Subsingleton (UdotSl.word w lam mu hw s ≫ UdotSl.word v mu nu hv t).X.ι :=
      inferInstanceAs (Subsingleton (PUnit × PUnit))
    refine Karoubi.hom_ext _ _ ((rep_comp_one_summand (rep_split_join hw hv s t).2
      (rep_split_join hw hv s t).1 PUnit.unit).ext (ρ' := fun _ _ => (1 : SlCell m)) ?_
        fun _ _ => one_mul 1)
    rw [Karoubi.id_f]
    change Rep (hcomp₂ (𝟙 (UdotSl.word w lam mu hw s).X) (𝟙 (UdotSl.word v mu nu hv t).X)) _
    erw [hcomp₂_id]
    exact @rep_id_one _ _ _ _
      ‹Subsingleton (UdotSl.word w lam mu hw s ≫ UdotSl.word v mu nu hv t).X.ι›

variable {hw hv} {hw' : wordAct (KacMoody.act (slRoot m)) w' lam = mu}
  {hv' : wordAct (KacMoody.act (slRoot m)) v' mu = nu} {γ : SlCell m}

/-- **A diagram beside a word that acts after it.** -/
theorem wordDiagram_whisk_left (hγ : γ ∈ uCells lam w w')
    (hd : γ ∈ PreCell.homogeneousPart ℤ (uDeg m) (s - t)) (q : ℤ) :
    wordDiagram (wordAct_append_of_eq hw hv) (wordAct_append_of_eq hw' hv) (whisk ℤ v [] γ)
        (s + q) (t + q) ≫ (splitIso hw' hv t q).hom =
      (splitIso hw hv s q).hom ≫ wordDiagram hw hw' γ s t ▷ UdotSl.word v mu nu hv q := by
  have : Subsingleton (UdotSl.word (v ++ w') lam nu (wordAct_append_of_eq hw' hv) (t + q)).X.ι :=
    inferInstanceAs (Subsingleton PUnit)
  have : Subsingleton (UdotSl.word w lam mu hw s ≫ UdotSl.word v mu nu hv q).X.ι :=
    inferInstanceAs (Subsingleton (PUnit × PUnit))
  have h₁ : whisk ℤ v [] γ ∈ uCells lam (v ++ w) (v ++ w') :=
    Hom₂.whisk_mem_cells_of_eq v [] rfl (List.append_nil _) (List.append_nil _) hγ
  have h₂ : Rep (wordDiagram hw hw' γ s t ▷ UdotSl.word v mu nu hv q).f
      fun _ _ => whisk ℤ v [] γ := by
    intro i j
    have : Subsingleton (UdotSl.word v mu nu hv q).X.ι := inferInstanceAs (Subsingleton PUnit)
    obtain ⟨hm, e⟩ := (rep_wordDiagram (hx := hw) (hy := hw') hγ hd).matCompMap
      (rep_id_one (UdotSl.word v mu nu hv q).X) i j
    refine ⟨h₁, ?_⟩
    change ((hcomp₂ (wordDiagram hw hw' γ s t).f (𝟙 (UdotSl.word v mu nu hv q).X)) i j).1 = _
    erw [hcomp₂_matCompMap]
    refine e.trans (cell_congr ?_)
    change whisk ℤ v [] γ * whisk ℤ [] w' (1 : SlCell m) = whisk ℤ v [] γ
    rw [map_one, mul_one]
  refine Karoubi.hom_ext _ _ ((rep_comp_one_summand (rep_wordDiagram h₁
    (mem_homogeneousPart_of_eq (whisk_mem_homogeneousPart _ _ hd) (by ring)))
      (rep_split_join hw' hv t q).1 PUnit.unit).ext
        (rep_comp_one_summand (rep_split_join hw hv s q).1 h₂ (PUnit.unit, PUnit.unit))
          fun _ _ => ?_)
  rw [one_mul, mul_one]

/-- **A diagram beside a word that acts before it.** -/
theorem wordDiagram_whisk_right (hγ : γ ∈ uCells mu v v')
    (hd : γ ∈ PreCell.homogeneousPart ℤ (uDeg m) (s - t)) (q : ℤ) :
    wordDiagram (wordAct_append_of_eq hw hv) (wordAct_append_of_eq hw hv') (whisk ℤ [] w γ)
        (q + s) (q + t) ≫ (splitIso hw hv' q t).hom =
      (splitIso hw hv q s).hom ≫ UdotSl.word w lam mu hw q ◁ wordDiagram hv hv' γ s t := by
  have : Subsingleton (UdotSl.word (v' ++ w) lam nu (wordAct_append_of_eq hw hv') (q + t)).X.ι :=
    inferInstanceAs (Subsingleton PUnit)
  have : Subsingleton (UdotSl.word w lam mu hw q ≫ UdotSl.word v mu nu hv s).X.ι :=
    inferInstanceAs (Subsingleton (PUnit × PUnit))
  have h₁ : whisk ℤ [] w γ ∈ uCells lam (v ++ w) (v' ++ w) :=
    Hom₂.whisk_mem_cells_of_eq [] w hw rfl rfl hγ
  have h₂ : Rep (UdotSl.word w lam mu hw q ◁ wordDiagram hv hv' γ s t).f
      fun _ _ => whisk ℤ [] w γ := by
    intro i j
    have : Subsingleton (UdotSl.word w lam mu hw q).X.ι := inferInstanceAs (Subsingleton PUnit)
    obtain ⟨hm, e⟩ := (rep_id_one (UdotSl.word w lam mu hw q).X).matCompMap
      (rep_wordDiagram (hx := hv) (hy := hv') hγ hd) i j
    refine ⟨h₁, ?_⟩
    change ((hcomp₂ (𝟙 (UdotSl.word w lam mu hw q).X) (wordDiagram hv hv' γ s t).f) i j).1 = _
    erw [hcomp₂_matCompMap]
    refine e.trans (cell_congr ?_)
    change whisk ℤ v [] (1 : SlCell m) * whisk ℤ [] w γ = whisk ℤ [] w γ
    rw [map_one, one_mul]
  refine Karoubi.hom_ext _ _ ((rep_comp_one_summand (rep_wordDiagram h₁
    (mem_homogeneousPart_of_eq (whisk_mem_homogeneousPart _ _ hd) (by ring)))
      (rep_split_join hw hv' q t).1 PUnit.unit).ext
        (rep_comp_one_summand (rep_split_join hw hv q s).1 h₂ (PUnit.unit, PUnit.unit))
          fun _ _ => ?_)
  rw [one_mul, mul_one]

end Splitting

/-- The ladder of a word between two given objects, one for each end. -/
abbrev objLadder (ρ : KacMoody.Letter (Fin (m - 1)) → Rung m) (o : Wt m → Foam m) (w : Word m)
    (lam mu : Wt m) (t : ℤ) : o lam ⟶ o mu :=
  Foam.ladderSum (o lam) (o mu) (w.map ρ) t

/-- The values on words of functors on the categories of 1-morphisms: the isomorphisms with
ladders, the isomorphisms with composites, natural in each factor, their agreement with
composition, and the foams of the generators. A letter `l` has the rung `ρ l`, a generating diagram
`g` the foam `φ g`. -/
structure WordValues (ρ : KacMoody.Letter (Fin (m - 1)) → Rung m) (φ : UGen m → Cell m)
    (o : Wt m → Foam m)
    (G : ∀ lam mu, (UdotSl.obj m lam ⟶ UdotSl.obj m mu) ⥤ (o lam ⟶ o mu)) where
  /-- A word goes to its ladder. -/
  ι : ∀ (w : Word m) (lam mu : Wt m) (hw : wordAct (KacMoody.act (slRoot m)) w lam = mu) (t : ℤ),
    (G lam mu).obj (UdotSl.word w lam mu hw t) ≅ objLadder ρ o w lam mu t
  /-- A composite goes to the composite. -/
  compIso : ∀ {lam mu nu : Wt m} (f : UdotSl.obj m lam ⟶ UdotSl.obj m mu)
    (g : UdotSl.obj m mu ⟶ UdotSl.obj m nu),
    (G lam nu).obj (f ≫ g) ≅ (G lam mu).obj f ≫ (G mu nu).obj g
  /-- The second factor is natural. -/
  map_whiskerLeft : ∀ {lam mu nu : Wt m} (f : UdotSl.obj m lam ⟶ UdotSl.obj m mu)
    {g g' : UdotSl.obj m mu ⟶ UdotSl.obj m nu} (η : g ⟶ g'),
    (G lam nu).map (f ◁ η) ≫ (compIso f g').hom =
      (compIso f g).hom ≫ (G lam mu).obj f ◁ (G mu nu).map η
  /-- The first factor is natural. -/
  map_whiskerRight : ∀ {lam mu nu : Wt m} {f f' : UdotSl.obj m lam ⟶ UdotSl.obj m mu}
    (η : f ⟶ f') (g : UdotSl.obj m mu ⟶ UdotSl.obj m nu),
    (G lam nu).map (η ▷ g) ≫ (compIso f' g).hom =
      (compIso f g).hom ≫ (G lam mu).map η ▷ (G mu nu).obj g
  /-- Concatenation of words. -/
  ι_comp : ∀ (w v : Word m) (lam mu nu : Wt m)
    (hw : wordAct (KacMoody.act (slRoot m)) w lam = mu)
    (hv : wordAct (KacMoody.act (slRoot m)) v mu = nu) (s t : ℤ),
    (ι (v ++ w) lam nu (wordAct_append_of_eq hw hv) (s + t)).inv ≫
        (G lam nu).map (split hw hv s t) ≫
        (compIso (UdotSl.word w lam mu hw s) (UdotSl.word v mu nu hv t)).hom ≫
          (ι w lam mu hw s).hom ▷ (G mu nu).obj (UdotSl.word v mu nu hv t) ≫
            objLadder ρ o w lam mu s ◁ (ι v mu nu hv t).hom =
      Foam.matrix 1 (objLadder ρ o (v ++ w) lam nu (s + t))
        (objLadder ρ o w lam mu s ≫ objLadder ρ o v mu nu t)
  /-- The foams of the generators. -/
  ι_gen : ∀ (g : UGen m) (mu : Wt m)
    (hd : wordAct (KacMoody.act (slRoot m)) (g.dom KacMoody.leftDom) (g.reg KacMoody.leftReg) = mu)
    (hc : wordAct (KacMoody.act (slRoot m)) (g.cod KacMoody.leftCod) (g.reg KacMoody.leftReg) = mu)
    (s t : ℤ), s - t = uDeg m g →
    (ι (g.dom KacMoody.leftDom) (g.reg KacMoody.leftReg) mu hd s).inv ≫
        (G (g.reg KacMoody.leftReg) mu).map
          (wordDiagram hd hc (FreeAlgebra.ι ℤ ([], g, [])) s t) ≫
        (ι (g.cod KacMoody.leftCod) (g.reg KacMoody.leftReg) mu hc t).hom =
      Foam.matrix (φ g) _ _

variable {N : ℕ} {ρ : KacMoody.Letter (Fin (m - 1)) → Rung m} {φ : UGen m → Cell m}

/-- A pseudofunctor and a whiskering on the left, through the comparison of composites. -/
theorem map₂_whiskerLeft_mapComp {B C : Type*} [Bicategory B] [Bicategory C]
    (F : Pseudofunctor B C) {a b c : B} (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') :
    F.map₂ (f ◁ η) ≫ (F.mapComp f g').hom = (F.mapComp f g).hom ≫ F.map f ◁ F.map₂ η := by
  simp

/-- A pseudofunctor and a whiskering on the right, through the comparison of composites. -/
theorem map₂_whiskerRight_mapComp {B C : Type*} [Bicategory B] [Bicategory C]
    (F : Pseudofunctor B C) {a b c : B} {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) :
    F.map₂ (η ▷ g) ≫ (F.mapComp f' g).hom = (F.mapComp f g).hom ≫ F.map₂ η ▷ F.map g := by
  simp

/-- Two commuting squares side by side. -/
theorem square_comp {C : Type*} [Category C] {X Y Z W V U : C} {a : X ⟶ Y} {b : Y ⟶ Z}
    {c : X ⟶ W} {d : W ⟶ Z} {e : Z ⟶ V} {f : W ⟶ U} {g : U ⟶ V} (h₁ : a ≫ b = c ≫ d)
    (h₂ : d ≫ e = f ≫ g) : a ≫ (b ≫ e) = (c ≫ f) ≫ g := by
  rw [reassoc_of% h₁, h₂, Category.assoc]

/-- A square beside a later factor, read between isomorphic ends. -/
theorem square_whiskerRight {B : Type*} [Bicategory B] {a b c : B} {X X' Lx Lx' : a ⟶ c}
    {Y Y' Ly Ly' : a ⟶ b} {Z Lz : b ⟶ c} (ιx : X ≅ Lx) (ιx' : X' ≅ Lx') (ιy : Y ≅ Ly)
    (ιy' : Y' ≅ Ly') (ιz : Z ≅ Lz) {η : X ⟶ X'} {θ : Y ⟶ Y'} {p : X ⟶ Y ≫ Z}
    {p' : X' ⟶ Y' ≫ Z} (sq : η ≫ p' = p ≫ θ ▷ Z) :
    (ιx.inv ≫ η ≫ ιx'.hom) ≫ ιx'.inv ≫ p' ≫ ιy'.hom ▷ Z ≫ Ly' ◁ ιz.hom =
      (ιx.inv ≫ p ≫ ιy.hom ▷ Z ≫ Ly ◁ ιz.hom) ≫ (ιy.inv ≫ θ ≫ ιy'.hom) ▷ Lz := by
  simp [reassoc_of% sq, whisker_exchange_assoc, whisker_exchange]

/-- A square beside an earlier factor, read between isomorphic ends. -/
theorem square_whiskerLeft {B : Type*} [Bicategory B] {a b c : B} {X X' Lx Lx' : a ⟶ c}
    {Y Ly : a ⟶ b} {Z Z' Lz Lz' : b ⟶ c} (ιx : X ≅ Lx) (ιx' : X' ≅ Lx') (ιy : Y ≅ Ly)
    (ιz : Z ≅ Lz) (ιz' : Z' ≅ Lz') {η : X ⟶ X'} {θ : Z ⟶ Z'} {p : X ⟶ Y ≫ Z}
    {p' : X' ⟶ Y ≫ Z'} (sq : η ≫ p' = p ≫ Y ◁ θ) :
    (ιx.inv ≫ η ≫ ιx'.hom) ≫ ιx'.inv ≫ p' ≫ ιy.hom ▷ Z' ≫ Ly ◁ ιz'.hom =
      (ιx.inv ≫ p ≫ ιy.hom ▷ Z ≫ Ly ◁ ιz.hom) ≫ Ly ◁ (ιz.inv ≫ θ ≫ ιz'.hom) := by
  simp [reassoc_of% sq, whisker_exchange_assoc]

section Determined

variable {o : Wt m → Foam m}
  {G H : ∀ lam mu, (UdotSl.obj m lam ⟶ UdotSl.obj m mu) ⥤ (o lam ⟶ o mu)}

/-- The value of a 2-morphism between words, read between their ladders. -/
def WordValues.val (W : WordValues ρ φ o G) {lam mu : Wt m} {x y : Word m}
    {hx : wordAct (KacMoody.act (slRoot m)) x lam = mu}
    {hy : wordAct (KacMoody.act (slRoot m)) y lam = mu} {s t : ℤ}
    (η : UdotSl.word x lam mu hx s ⟶ UdotSl.word y lam mu hy t) :
    objLadder ρ o x lam mu s ⟶ objLadder ρ o y lam mu t :=
  (W.ι x lam mu hx s).inv ≫ (G lam mu).map η ≫ (W.ι y lam mu hy t).hom

/-- **A 2-functor with given images of words and generating diagrams has values on words**, and they
are foams where its own are. -/
theorem exists_wordValues {Φ : Pseudofunctor (UdotSl ℤ m) (Foam m)}
    {ι : ∀ (w : Word m) (lam mu : Wt m) (hw : wordAct (KacMoody.act (slRoot m)) w lam = mu) (t : ℤ),
      Φ.map (UdotSl.word w lam mu hw t) ≅
        objLadder ρ (fun lam => Φ.obj (UdotSl.obj m lam)) w lam mu t}
    (hι : AreImages Φ (fun w => w.map ρ) φ ι) (h : ∀ lam, Φ.obj (UdotSl.obj m lam) = o lam) :
    ∃ W : WordValues ρ φ o fun lam mu => Φ.mapFunctor _ _ ⋙ homCongr (h lam) (h mu),
      ∀ {lam mu : Wt m} {x y : Word m} {hx : wordAct (KacMoody.act (slRoot m)) x lam = mu}
        {hy : wordAct (KacMoody.act (slRoot m)) y lam = mu} {s t : ℤ}
        (η : UdotSl.word x lam mu hx s ⟶ UdotSl.word y lam mu hy t) (c : Cell m),
        W.val η = Foam.matrix c _ _ ↔
          (ι x lam mu hx s).inv ≫ Φ.map₂ η ≫ (ι y lam mu hy t).hom = Foam.matrix c _ _ := by
  obtain rfl : (fun lam => Φ.obj (UdotSl.obj m lam)) = o := funext h
  exact ⟨{
    ι := ι
    compIso := fun f g => Φ.mapComp f g
    map_whiskerLeft := fun f _ _ η => map₂_whiskerLeft_mapComp Φ f η
    map_whiskerRight := fun η g => map₂_whiskerRight_mapComp Φ η g
    ι_comp := hι.comp
    ι_gen := hι.diagram }, fun _ _ => Iff.rfl⟩

variable (W : WordValues ρ φ o G)

/-- Values compose. -/
theorem WordValues.val_comp {lam mu : Wt m} {x y z : Word m}
    {hx : wordAct (KacMoody.act (slRoot m)) x lam = mu}
    {hy : wordAct (KacMoody.act (slRoot m)) y lam = mu}
    {hz : wordAct (KacMoody.act (slRoot m)) z lam = mu} {s t r : ℤ}
    (η : UdotSl.word x lam mu hx s ⟶ UdotSl.word y lam mu hy t)
    (θ : UdotSl.word y lam mu hy t ⟶ UdotSl.word z lam mu hz r) :
    W.val (η ≫ θ) = W.val η ≫ W.val θ := by
  simp [WordValues.val]

/-- An identity has the identity as its value. -/
theorem WordValues.val_id {lam mu : Wt m} {x : Word m}
    {hx : wordAct (KacMoody.act (slRoot m)) x lam = mu} {s : ℤ} :
    W.val (𝟙 (UdotSl.word x lam mu hx s)) = 𝟙 _ := by
  simp [WordValues.val]

variable {lam mu nu : Wt m} {w v w' v' : Word m}
  {hw : wordAct (KacMoody.act (slRoot m)) w lam = mu}
  {hv : wordAct (KacMoody.act (slRoot m)) v mu = nu}
  {hw' : wordAct (KacMoody.act (slRoot m)) w' lam = mu}
  {hv' : wordAct (KacMoody.act (slRoot m)) v' mu = nu} {s t : ℤ}

/-- The unit foam between a ladder and the composite of its two parts has an inverse. -/
theorem WordValues.isIso_matrix_one (hw : wordAct (KacMoody.act (slRoot m)) w lam = mu)
    (hv : wordAct (KacMoody.act (slRoot m)) v mu = nu) (s t : ℤ) (W : WordValues ρ φ o G) :
    IsIso (Foam.matrix 1 (objLadder ρ o (v ++ w) lam nu (s + t))
      (objLadder ρ o w lam mu s ≫ objLadder ρ o v mu nu t)) := by
  rw [← W.ι_comp w v lam mu nu hw hv s t]
  have : IsIso (split hw hv s t) := (splitIso hw hv s t).isIso_hom
  infer_instance

/-- **The value of a diagram beside a word that acts after it.** -/
theorem WordValues.val_whisk_left {γ : SlCell m} (hγ : γ ∈ uCells lam w w')
    (hd : γ ∈ PreCell.homogeneousPart ℤ (uDeg m) (s - t)) (q : ℤ) :
    W.val (wordDiagram (wordAct_append_of_eq hw hv) (wordAct_append_of_eq hw' hv)
        (whisk ℤ v [] γ) (s + q) (t + q)) ≫
        Foam.matrix 1 (objLadder ρ o (v ++ w') lam nu (t + q))
          (objLadder ρ o w' lam mu t ≫ objLadder ρ o v mu nu q) =
      Foam.matrix 1 (objLadder ρ o (v ++ w) lam nu (s + q))
          (objLadder ρ o w lam mu s ≫ objLadder ρ o v mu nu q) ≫
        W.val (wordDiagram hw hw' γ s t) ▷ objLadder ρ o v mu nu q := by
  rw [← W.ι_comp w' v lam mu nu hw' hv t q, ← W.ι_comp w v lam mu nu hw hv s q,
    ← Category.assoc ((G lam nu).map (split hw' hv t q)),
    ← Category.assoc ((G lam nu).map (split hw hv s q))]
  refine square_whiskerRight _ _ _ _ _ (square_comp ?_ (W.map_whiskerRight _ _))
  exact ((G lam nu).map_comp _ _).symm.trans
    ((congrArg (G lam nu).map (wordDiagram_whisk_left hγ hd q)).trans ((G lam nu).map_comp _ _))

/-- **The value of a diagram beside a word that acts before it.** -/
theorem WordValues.val_whisk_right {γ : SlCell m} (hγ : γ ∈ uCells mu v v')
    (hd : γ ∈ PreCell.homogeneousPart ℤ (uDeg m) (s - t)) (q : ℤ) :
    W.val (wordDiagram (wordAct_append_of_eq hw hv) (wordAct_append_of_eq hw hv')
        (whisk ℤ [] w γ) (q + s) (q + t)) ≫
        Foam.matrix 1 (objLadder ρ o (v' ++ w) lam nu (q + t))
          (objLadder ρ o w lam mu q ≫ objLadder ρ o v' mu nu t) =
      Foam.matrix 1 (objLadder ρ o (v ++ w) lam nu (q + s))
          (objLadder ρ o w lam mu q ≫ objLadder ρ o v mu nu s) ≫
        objLadder ρ o w lam mu q ◁ W.val (wordDiagram hv hv' γ s t) := by
  rw [← W.ι_comp w v' lam mu nu hw hv' q t, ← W.ι_comp w v lam mu nu hw hv q s,
    ← Category.assoc ((G lam nu).map (split hw hv' q t)),
    ← Category.assoc ((G lam nu).map (split hw hv q s))]
  refine square_whiskerLeft _ _ _ _ _ (square_comp ?_ (W.map_whiskerLeft _ _))
  exact ((G lam nu).map_comp _ _).symm.trans
    ((congrArg (G lam nu).map (wordDiagram_whisk_right hγ hd q)).trans ((G lam nu).map_comp _ _))

variable (W' : WordValues ρ φ o H)

/-- **The value of a layer is that of its generator beside its words.** -/
theorem val_layer (g : UGen m) (u v : Word m) {lam nu : Wt m}
    (hreg : g.reg KacMoody.leftReg = wordAct (KacMoody.act (slRoot m)) v lam)
    (hends : wordAct (KacMoody.act (slRoot m)) (g.dom KacMoody.leftDom)
        (g.reg KacMoody.leftReg) =
      wordAct (KacMoody.act (slRoot m)) (g.cod KacMoody.leftCod) (g.reg KacMoody.leftReg))
    (hx : wordAct (KacMoody.act (slRoot m)) (u ++ g.dom KacMoody.leftDom ++ v) lam = nu)
    (hy : wordAct (KacMoody.act (slRoot m)) (u ++ g.cod KacMoody.leftCod ++ v) lam = nu)
    {s t : ℤ} (hst : s - t = uDeg m g) :
    W.val (wordDiagram hx hy (FreeAlgebra.ι ℤ (u, g, v)) s t) =
      W'.val (wordDiagram hx hy (FreeAlgebra.ι ℤ (u, g, v)) s t) := by
  obtain ⟨lam₁, hlam₁⟩ : ∃ lam₁, lam₁ = g.reg KacMoody.leftReg := ⟨_, rfl⟩
  obtain ⟨mu, hd⟩ : ∃ mu, wordAct (KacMoody.act (slRoot m)) (g.dom KacMoody.leftDom)
      (g.reg KacMoody.leftReg) = mu := ⟨_, rfl⟩
  have hc := hends.symm.trans hd
  have hv : wordAct (KacMoody.act (slRoot m)) v lam = g.reg KacMoody.leftReg := hreg.symm
  have hu : wordAct (KacMoody.act (slRoot m)) u mu = nu := by
    rw [← hd, ← hv, ← wordAct_append, ← wordAct_append]
    exact hx
  have hγ : (FreeAlgebra.ι ℤ ([], g, []) : SlCell m) ∈
      uCells (g.reg KacMoody.leftReg) (g.dom KacMoody.leftDom) (g.cod KacMoody.leftCod) :=
    gen_mem_cells g hends
  have hdeg : (FreeAlgebra.ι ℤ ([], g, []) : SlCell m) ∈
      PreCell.homogeneousPart ℤ (uDeg m) (s - t) :=
    mem_homogeneousPart_of_eq (ι_mem_homogeneousPart _) hst.symm
  have base : W.val (wordDiagram hd hc (FreeAlgebra.ι ℤ ([], g, [])) s t) =
      W'.val (wordDiagram hd hc (FreeAlgebra.ι ℤ ([], g, [])) s t) :=
    (W.ι_gen g mu hd hc s t hst).trans (W'.ι_gen g mu hd hc s t hst).symm
  -- the word that acts after the generator
  have hγ₂ : whisk ℤ u [] (FreeAlgebra.ι ℤ ([], g, []) : SlCell m) ∈
      uCells (g.reg KacMoody.leftReg) (u ++ g.dom KacMoody.leftDom)
        (u ++ g.cod KacMoody.leftCod) :=
    Hom₂.whisk_mem_cells_of_eq u [] rfl (List.append_nil _) (List.append_nil _) hγ
  have step : W.val (wordDiagram (wordAct_append_of_eq hd hu) (wordAct_append_of_eq hc hu)
        (whisk ℤ u [] (FreeAlgebra.ι ℤ ([], g, []))) (s + 0) (t + 0)) =
      W'.val (wordDiagram (wordAct_append_of_eq hd hu) (wordAct_append_of_eq hc hu)
        (whisk ℤ u [] (FreeAlgebra.ι ℤ ([], g, []))) (s + 0) (t + 0)) := by
    have := W.isIso_matrix_one hc hu t 0
    rw [← cancel_mono (Foam.matrix 1 (objLadder ρ o (u ++ g.cod KacMoody.leftCod)
        (g.reg KacMoody.leftReg) nu (t + 0))
      (objLadder ρ o (g.cod KacMoody.leftCod) (g.reg KacMoody.leftReg) mu t ≫
        objLadder ρ o u mu nu 0)), W.val_whisk_left (hw := hd) (hw' := hc) (hv := hu) hγ hdeg 0,
      W'.val_whisk_left (hw := hd) (hw' := hc) (hv := hu) hγ hdeg 0, base]
  -- the word that acts before it
  have hd₂ : whisk ℤ u [] (FreeAlgebra.ι ℤ ([], g, []) : SlCell m) ∈
      PreCell.homogeneousPart ℤ (uDeg m) ((s + 0) - (t + 0)) :=
    mem_homogeneousPart_of_eq (whisk_mem_homogeneousPart _ _ hdeg) (by ring)
  have key : W.val (wordDiagram (wordAct_append_of_eq hv (wordAct_append_of_eq hd hu))
        (wordAct_append_of_eq hv (wordAct_append_of_eq hc hu))
        (whisk ℤ [] v (whisk ℤ u [] (FreeAlgebra.ι ℤ ([], g, [])))) (0 + (s + 0)) (0 + (t + 0))) =
      W'.val (wordDiagram (wordAct_append_of_eq hv (wordAct_append_of_eq hd hu))
        (wordAct_append_of_eq hv (wordAct_append_of_eq hc hu))
        (whisk ℤ [] v (whisk ℤ u [] (FreeAlgebra.ι ℤ ([], g, []))))
          (0 + (s + 0)) (0 + (t + 0))) := by
    have := W.isIso_matrix_one hv (wordAct_append_of_eq hc hu) 0 (t + 0)
    rw [← cancel_mono (Foam.matrix 1 (objLadder ρ o (u ++ g.cod KacMoody.leftCod ++ v) lam nu
        (0 + (t + 0)))
      (objLadder ρ o v lam (g.reg KacMoody.leftReg) 0 ≫ objLadder ρ o (u ++ g.cod KacMoody.leftCod)
        (g.reg KacMoody.leftReg) nu (t + 0))),
      W.val_whisk_right (hw := hv) (hv := wordAct_append_of_eq hd hu)
        (hv' := wordAct_append_of_eq hc hu) hγ₂ hd₂ 0,
      W'.val_whisk_right (hw := hv) (hv := wordAct_append_of_eq hd hu)
        (hv' := wordAct_append_of_eq hc hu) hγ₂ hd₂ 0, step]
  have e : whisk ℤ [] v (whisk ℤ u [] (FreeAlgebra.ι ℤ ([], g, []) : SlCell m)) =
      FreeAlgebra.ι ℤ (u, g, v) := by
    simp [whisk_ι]
  rw [e] at key
  have conv : ∀ s' t' : ℤ, s' = s → t' = t →
      W.val (wordDiagram hx hy (FreeAlgebra.ι ℤ (u, g, v)) s' t') =
        W'.val (wordDiagram hx hy (FreeAlgebra.ι ℤ (u, g, v)) s' t') →
      W.val (wordDiagram hx hy (FreeAlgebra.ι ℤ (u, g, v)) s t) =
        W'.val (wordDiagram hx hy (FreeAlgebra.ι ℤ (u, g, v)) s t) := by
    rintro _ _ rfl rfl h
    exact h
  exact conv _ _ (by simp) (by simp) key

/-- **The values of the generators determine those of all diagrams.** -/
theorem val_prod : ∀ (d : List (Layer (KacMoody.Letter (Fin (m - 1))) (UGen m))) {lam mu : Wt m}
    {x y : Word m} (hx : wordAct (KacMoody.act (slRoot m)) x lam = mu)
    (hy : wordAct (KacMoody.act (slRoot m)) y lam = mu) {s t : ℤ},
    IsDiag (KacMoody.act (slRoot m)) (KacMoody.Gen.reg KacMoody.leftReg)
      (KacMoody.Gen.dom KacMoody.leftDom) (KacMoody.Gen.cod KacMoody.leftCod) lam x y d →
    layersDeg (uDeg m) d = s - t →
    W.val (wordDiagram hx hy (d.map (FreeAlgebra.ι ℤ)).prod s t) =
      W'.val (wordDiagram hx hy (d.map (FreeAlgebra.ι ℤ)).prod s t)
  | [], lam, mu, x, y, hx, hy, s, t, hd, hdeg => by
    obtain rfl : x = y := hd
    obtain rfl : s = t := by simp [layersDeg] at hdeg; omega
    have e : wordDiagram hx hy (([] : List (Layer _ (UGen m))).map (FreeAlgebra.ι ℤ)).prod s s =
        𝟙 _ := eq_of_rep (γ := 1) (rep_wordDiagram (one_mem_cells _ _)
          (mem_homogeneousPart_of_eq one_mem_homogeneousPart (sub_self _).symm)) rep_id_word
    rw [e, W.val_id, W'.val_id]
  | (u, g, v) :: d, lam, mu, x, y, hx, hy, s, t, hd, hdeg => by
    obtain ⟨hreg, hends, rfl, hd'⟩ := isDiag_cons_iff.1 hd
    have hz : wordAct (KacMoody.act (slRoot m)) (u ++ g.cod KacMoody.leftCod ++ v) lam = mu := by
      rw [hd'.wordAct_eq]; exact hy
    rw [layersDeg_cons] at hdeg
    have hl : (FreeAlgebra.ι ℤ (u, g, v) : SlCell m) ∈
        uCells lam (u ++ g.dom KacMoody.leftDom ++ v) (u ++ g.cod KacMoody.leftCod ++ v) :=
      ι_mem_cells ⟨hreg, hends, rfl, rfl⟩
    have hdl : (FreeAlgebra.ι ℤ (u, g, v) : SlCell m) ∈
        PreCell.homogeneousPart ℤ (uDeg m) (s - (s - uDeg m g)) :=
      mem_homogeneousPart_of_eq (ι_mem_homogeneousPart _) (by simp)
    have hdd : (d.map (FreeAlgebra.ι ℤ)).prod ∈
        PreCell.homogeneousPart ℤ (uDeg m) (s - uDeg m g - t) :=
      mem_homogeneousPart_of_eq (prod_mem_homogeneousPart d) (by dsimp only at hdeg; omega)
    rw [List.map_cons, List.prod_cons,
      wordDiagram_mul (hy := hz) hl (prod_mem_cells hd') hdl hdd, W.val_comp, W'.val_comp,
      val_layer W W' g u v hreg hends hx hz (by ring),
      val_prod d hz hy hd' (by dsimp only at hdeg; omega)]

variable [∀ lam mu, (G lam mu).Additive] [∀ lam mu, (H lam mu).Additive]

/-- **Two families with values on words agree on every 2-morphism between words.** -/
theorem val_eq_val {lam mu : Wt m} {x y : Word m}
    {hx : wordAct (KacMoody.act (slRoot m)) x lam = mu}
    {hy : wordAct (KacMoody.act (slRoot m)) y lam = mu} {s t : ℤ}
    (η : UdotSl.word x lam mu hx s ⟶ UdotSl.word y lam mu hy t) : W.val η = W'.val η := by
  obtain ⟨γ, hγ, hd, hr⟩ := exists_rep_word η
  obtain rfl : η = wordDiagram hx hy γ s t := eq_of_rep hr (rep_wordDiagram hγ hd)
  suffices key : ∀ γ ∈ uCells lam x y, ∃ η : UdotSl.word x lam mu hx s ⟶ UdotSl.word y lam mu hy t,
      Rep η.f (fun _ _ => PresentedBicategory.proj ℤ (uDeg m) (s - t) γ) ∧
        W.val η = W'.val η by
    obtain ⟨η', hr', e⟩ := key γ hγ
    rw [proj_of_mem hd, if_pos rfl] at hr'
    rwa [← eq_of_rep hr' (rep_wordDiagram hγ hd)]
  intro c hc
  induction hc using Submodule.span_induction with
  | zero =>
    refine ⟨0, fun _ _ => ⟨by simp, ?_⟩, by simp [WordValues.val]⟩
    exact ((cell_zero _ _).symm.trans (cell_congr (map_zero _).symm))
  | add a b _ _ ha hb =>
    obtain ⟨η₁, h₁, e₁⟩ := ha
    obtain ⟨η₂, h₂, e₂⟩ := hb
    refine ⟨η₁ + η₂, ?_, ?_⟩
    · have := h₁.add h₂
      intro i j
      obtain ⟨hm, e⟩ := this i j
      exact ⟨map_add (proj ℤ (uDeg m) (s - t)) a b ▸ hm,
        e.trans (cell_congr (map_add _ a b).symm)⟩
    · simp only [WordValues.val, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add] at *
      rw [e₁, e₂]
  | smul r a _ ha =>
    obtain ⟨η₁, h₁, e₁⟩ := ha
    refine ⟨r • η₁, ?_, ?_⟩
    · rw [show (r • η₁).f = r • η₁.f from map_zsmul (Karoubi.inclusionHom _ _) r η₁]
      intro i j
      obtain ⟨hm, e⟩ := rep_zsmul h₁ r i j
      exact ⟨map_zsmul (proj ℤ (uDeg m) (s - t)) r a ▸ hm,
        e.trans (cell_congr (map_zsmul _ r a).symm)⟩
    · simp only [WordValues.val, Functor.map_zsmul, Preadditive.zsmul_comp,
        Preadditive.comp_zsmul] at *
      rw [e₁]
  | mem c hc =>
    obtain ⟨d, hd, rfl⟩ := hc
    by_cases hn : layersDeg (uDeg m) d = s - t
    · refine ⟨wordDiagram hx hy (d.map (FreeAlgebra.ι ℤ)).prod s t, ?_, val_prod W W' d hx hy hd hn⟩
      rw [proj_of_mem (prod_mem_homogeneousPart d), if_pos hn.symm]
      exact rep_wordDiagram (prod_mem_cells hd) (hn ▸ prod_mem_homogeneousPart d)
    · refine ⟨0, fun _ _ => ?_, by simp [WordValues.val]⟩
      rw [proj_of_mem (prod_mem_homogeneousPart d), if_neg (Ne.symm hn)]
      exact ⟨zero_mem _, (cell_zero _ _).symm⟩

section MatExtension

open Limits

variable {C D : Type*} [Category C] [Preadditive C] [Category D] [Preadditive D]
  {F F' F'' : Mat_ C ⥤ D} [F.Additive] [F'.Additive]

/-- The projection of a formal sum to a summand. -/
def matProj (M : Mat_ C) (i : M.ι) : M ⟶ (Mat_.embedding C).obj (M.X i) :=
  M.isoBiproductEmbedding.hom ≫ biproduct.π _ i

/-- The inclusion of a summand in a formal sum. -/
def matIncl (M : Mat_ C) (i : M.ι) : (Mat_.embedding C).obj (M.X i) ⟶ M :=
  biproduct.ι (fun i => (Mat_.embedding C).obj (M.X i)) i ≫ M.isoBiproductEmbedding.inv

/-- A formal sum is the sum of its summands. -/
theorem matProj_total (M : Mat_ C) : ∑ i, matProj M i ≫ matIncl M i = 𝟙 M := by
  classical
  have h : ∀ i, matProj M i ≫ matIncl M i = M.isoBiproductEmbedding.hom ≫
      (biproduct.π (fun i => (Mat_.embedding C).obj (M.X i)) i ≫
        biproduct.ι (fun i => (Mat_.embedding C).obj (M.X i)) i) ≫ M.isoBiproductEmbedding.inv :=
    fun i => by simp [matProj, matIncl]
  rw [Finset.sum_congr rfl fun i _ => h i, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
    biproduct.total, Category.id_comp, Iso.hom_inv_id]

/-- The inclusions and projections of one summand compose to the identity, of two to zero. -/
theorem matIncl_matProj (M : Mat_ C) [DecidableEq M.ι] (i j : M.ι) :
    matIncl M i ≫ matProj M j = if h : i = j then eqToHom (by rw [h]) else 0 := by
  rw [matIncl, matProj, Category.assoc, Iso.inv_hom_id_assoc, biproduct.ι_π]

/-- The extension of a transformation from single summands to formal sums. -/
def matExtApp (α : Mat_.embedding C ⋙ F ⟶ Mat_.embedding C ⋙ F') (M : Mat_ C) :
    F.obj M ⟶ F'.obj M :=
  ∑ i, F.map (matProj M i) ≫ α.app (M.X i) ≫ F'.map (matIncl M i)

/-- The extension is natural. -/
theorem matExtApp_natural (α : Mat_.embedding C ⋙ F ⟶ Mat_.embedding C ⋙ F') {M K : Mat_ C}
    (f : M ⟶ K) : F.map f ≫ matExtApp α K = matExtApp α M ≫ F'.map f := by
  have key : ∀ i j, F.map (matIncl M i ≫ f ≫ matProj K j) ≫ α.app (K.X j) =
      α.app (M.X i) ≫ F'.map (matIncl M i ≫ f ≫ matProj K j) := fun i j => by
    obtain ⟨x, hx⟩ := (Mat_.embedding C).map_surjective (matIncl M i ≫ f ≫ matProj K j)
    rw [← hx]
    exact α.naturality x
  calc F.map f ≫ matExtApp α K
      = ∑ j, ∑ i, F.map (matProj M i) ≫ (F.map (matIncl M i ≫ f ≫ matProj K j) ≫
          α.app (K.X j)) ≫ F'.map (matIncl K j) := by
        rw [matExtApp, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Category.assoc, ← F.map_comp_assoc]
        rw [← Preadditive.sum_comp, ← Functor.map_sum]
        simp only [← Category.assoc, ← Preadditive.sum_comp, matProj_total, Category.id_comp]
    _ = ∑ i, F.map (matProj M i) ≫ α.app (M.X i) ≫ F'.map (matIncl M i) ≫ F'.map f := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [key, Category.assoc, ← F'.map_comp]
        rw [← Preadditive.comp_sum, ← Preadditive.comp_sum, ← Functor.map_sum]
        simp only [← Preadditive.comp_sum, matProj_total, Category.comp_id]
    _ = _ := by simp [matExtApp, Preadditive.sum_comp]

omit [F.Additive] in
/-- The extensions compose. -/
theorem matExtApp_comp (α : Mat_.embedding C ⋙ F ⟶ Mat_.embedding C ⋙ F')
    (β : Mat_.embedding C ⋙ F' ⟶ Mat_.embedding C ⋙ F'') (M : Mat_ C) :
    matExtApp α M ≫ matExtApp β M = matExtApp (α ≫ β) M := by
  classical
  simp only [matExtApp, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc,
    ← Functor.map_comp_assoc, NatTrans.comp_app]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [matIncl_matProj, dif_pos rfl, eqToHom_refl, F'.map_id, Category.id_comp]
  · intro j _ h
    rw [matIncl_matProj, dif_neg h]
    simp
  · simp

/-- The extension of the identity is the identity. -/
theorem matExtApp_id (M : Mat_ C) : matExtApp (𝟙 (Mat_.embedding C ⋙ F)) M = 𝟙 (F.obj M) := by
  simp only [matExtApp, NatTrans.id_app, Functor.comp_obj, Category.id_comp, ← F.map_comp,
    ← Functor.map_sum, matProj_total, F.map_id]

/-- An isomorphism between the restrictions of two additive functors to the single summands
extends to formal sums. -/
def matExtIso (α : Mat_.embedding C ⋙ F ≅ Mat_.embedding C ⋙ F') : F ≅ F' :=
  NatIso.ofComponents (fun M =>
    { hom := matExtApp α.hom M
      inv := matExtApp α.inv M
      hom_inv_id := by rw [matExtApp_comp, Iso.hom_inv_id, matExtApp_id]
      inv_hom_id := by rw [matExtApp_comp, Iso.inv_hom_id, matExtApp_id] })
    fun f => matExtApp_natural α.hom f

end MatExtension

/-- An isomorphism between the restrictions of two functors to a category extends to its
idempotent completion. -/
def karoubiExtIso {C D : Type*} [Category C] [Category D] {F F' : Karoubi C ⥤ D}
    (α : toKaroubi C ⋙ F ≅ toKaroubi C ⋙ F') : F ≅ F' :=
  NatIso.ofComponents
    (fun P =>
      { hom := F.map (Karoubi.decompId_i P) ≫ α.hom.app P.X ≫ F'.map (Karoubi.decompId_p P)
        inv := F'.map (Karoubi.decompId_i P) ≫ α.inv.app P.X ≫ F.map (Karoubi.decompId_p P)
        hom_inv_id := by
          simp only [Category.assoc, ← F'.map_comp_assoc, ← Karoubi.decomp_p]
          erw [← reassoc_of% α.hom.naturality P.p]
          simp only [← F.map_comp, Karoubi.decomp_p,
            ← Category.assoc, ← Karoubi.decompId]
          simp [← F.map_comp, ← Karoubi.decompId]
        inv_hom_id := by
          simp only [Category.assoc, ← F.map_comp_assoc, ← Karoubi.decomp_p]
          erw [← reassoc_of% α.inv.naturality P.p]
          simp only [← F'.map_comp, Karoubi.decomp_p,
            ← Category.assoc, ← Karoubi.decompId]
          simp [← F'.map_comp, ← Karoubi.decompId] })
    fun {P Q} f => by
      dsimp only
      rw [← F.map_comp_assoc, Karoubi.decompId_i_naturality, F.map_comp_assoc]
      erw [reassoc_of% α.hom.naturality f.f]
      simp only [← F'.map_comp, Category.assoc]
      congr 3
      ext
      simp [Karoubi.comp_p, Karoubi.p_comp]

/-- Equal readings between isomorphic ends give a natural comparison. -/
theorem conj_natural {C : Type*} [Category C] {X X' Y Y' L L' : C} (a : X ≅ L) (b : X' ≅ L')
    (c : Y ≅ L) (d : Y' ≅ L') {f : X ⟶ X'} {g : Y ⟶ Y'}
    (h : a.inv ≫ f ≫ b.hom = c.inv ≫ g ≫ d.hom) :
    f ≫ (b ≪≫ d.symm).hom = (a ≪≫ c.symm).hom ≫ g := by
  rw [Iso.inv_comp_eq] at h
  simp [reassoc_of% h]

include W W' in
/-- **Two families with values on words are isomorphic.** -/
theorem nonempty_iso (lam mu : Wt m) : Nonempty (G lam mu ≅ H lam mu) := by
  let J : Mat_ (SlDiagrams.weightObj m lam ⟶ SlDiagrams.weightObj m mu) ⥤
      (UdotSl.obj m lam ⟶ UdotSl.obj m mu) :=
    toKaroubi
      (FormalSums.of (SlDiagrams.weightObj m lam) ⟶ FormalSums.of (SlDiagrams.weightObj m mu))
  have hJ : J.Additive := ⟨fun {_ _ _ _} => rfl⟩
  have h1 : (J ⋙ G lam mu).Additive := inferInstance
  have h2 : (J ⋙ H lam mu).Additive := inferInstance
  have β : Mat_.embedding _ ⋙ J ⋙ G lam mu ≅ Mat_.embedding _ ⋙ J ⋙ H lam mu :=
    NatIso.ofComponents
      (fun z => W.ι z.1.1 lam mu z.1.2 z.2 ≪≫ (W'.ι z.1.1 lam mu z.1.2 z.2).symm)
      fun {z z'} f => by
        have h := val_eq_val W W'
          (x := z.1.1) (y := z'.1.1) (hx := z.1.2) (hy := z'.1.2) (s := z.2) (t := z'.2)
          (J.map ((Mat_.embedding (SlDiagrams.weightObj m lam ⟶ SlDiagrams.weightObj m mu)).map f))
        simp only [WordValues.val] at h
        exact conj_natural _ _ _ _ h
  exact ⟨karoubiExtIso (matExtIso (F := J ⋙ G lam mu) (F' := J ⋙ H lam mu) β :)⟩

end Determined

/-- **Two 2-functors with the same images of words and generating diagrams have the same images of
all diagrams.** -/
theorem eq_matrix_of_images {Φ Ψ : Pseudofunctor (UdotSl ℤ m) (Foam m)}
    (hΦ : ∀ {a b : UdotSl ℤ m} {f g : a ⟶ b} (η θ : f ⟶ g), Φ.map₂ (η + θ) = Φ.map₂ η + Φ.map₂ θ)
    (hΨ : ∀ {a b : UdotSl ℤ m} {f g : a ⟶ b} (η θ : f ⟶ g), Ψ.map₂ (η + θ) = Ψ.map₂ η + Ψ.map₂ θ)
    (h : ∀ lam, Φ.obj (UdotSl.obj m lam) = Ψ.obj (UdotSl.obj m lam))
    {ι : ∀ (w : Word m) (lam mu : Wt m) (hw : wordAct (KacMoody.act (slRoot m)) w lam = mu) (t : ℤ),
      Φ.map (UdotSl.word w lam mu hw t) ≅
        objLadder ρ (fun lam => Φ.obj (UdotSl.obj m lam)) w lam mu t}
    (hι : AreImages Φ (fun w => w.map ρ) φ ι)
    {κ : ∀ (w : Word m) (lam mu : Wt m) (hw : wordAct (KacMoody.act (slRoot m)) w lam = mu) (t : ℤ),
      Ψ.map (UdotSl.word w lam mu hw t) ≅
        objLadder ρ (fun lam => Ψ.obj (UdotSl.obj m lam)) w lam mu t}
    (hκ : AreImages Ψ (fun w => w.map ρ) φ κ) {lam mu : Wt m} {x y : Word m}
    {hx : wordAct (KacMoody.act (slRoot m)) x lam = mu}
    {hy : wordAct (KacMoody.act (slRoot m)) y lam = mu} {s t : ℤ}
    {η : UdotSl.word x lam mu hx s ⟶ UdotSl.word y lam mu hy t} {c : Cell m}
    (hc : (κ x lam mu hx s).inv ≫ Ψ.map₂ η ≫ (κ y lam mu hy t).hom = Foam.matrix c _ _) :
    (ι x lam mu hx s).inv ≫ Φ.map₂ η ≫ (ι y lam mu hy t).hom = Foam.matrix c _ _ := by
  obtain ⟨W, hW⟩ := exists_wordValues hι h
  obtain ⟨W', hW'⟩ := exists_wordValues hκ fun _ => rfl
  have h₁ lam mu : (Φ.mapFunctor (UdotSl.obj m lam) (UdotSl.obj m mu)).Additive := ⟨hΦ _ _⟩
  have h₂ lam mu : (Ψ.mapFunctor (UdotSl.obj m lam) (UdotSl.obj m mu)).Additive := ⟨hΨ _ _⟩
  have h₃ {a a' b b' : Foam m} (ha : a = a') (hb : b = b') := homCongr_additive ha hb
  exact (hW η c).1 ((val_eq_val W W' η).trans ((hW' η c).2 hc))

/-- **Two 2-functors with the values of the foamation for the same sum of labels have isomorphic
functors on 1-morphisms.** -/
theorem nonempty_homImage_iso_of_values {front : Bool}
    {Φ Ψ : Pseudofunctor (UdotSl ℤ m) (Foam m)} (hΦ : HasFoamationValues front N Φ)
    (hΨ : HasFoamationValues front N Ψ) (lam mu : Wt m) :
    Nonempty (homImage Φ hΦ.obj_eq lam mu ≅ homImage Ψ hΨ.obj_eq lam mu) := by
  obtain ⟨ι, hι⟩ := (hasFoamationValues_iff.1 hΦ).2.2
  obtain ⟨ι', hι'⟩ := (hasFoamationValues_iff.1 hΨ).2.2
  obtain ⟨W, -⟩ := exists_wordValues hι hΦ.obj_eq
  obtain ⟨W', -⟩ := exists_wordValues hι' hΨ.obj_eq
  have := hΦ.homImage_additive
  have := hΨ.homImage_additive
  exact nonempty_iso (G := fun lam mu => homImage Φ hΦ.obj_eq lam mu)
    (H := fun lam mu => homImage Ψ hΨ.obj_eq lam mu) W W' lam mu

end FurtherTheory.SkewHowe
