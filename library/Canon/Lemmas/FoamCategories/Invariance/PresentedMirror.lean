/-
Mirror images of presented 2-categories in a vertical axis.
-/
import Canon.Bicategory.Presented
import Canon.Lemmas.Bicategory.PresentedGraded

/-!
# Reading the diagrams of a presented 2-category from right to left

Let `neg` be a map on the objects such that a letter leads from `neg (l x)` back to `neg x`, and
let `mir` send every generating 2-morphism to one between the reversed words, over `neg` of the
object on its left.  Reversing all the words of a diagram, with every generator `g` replaced by
`mir g` times the scalar `sgn g`, maps spans of diagrams from `x` to `y` over `a` to spans from
the reversed `x` to the reversed `y` over `neg (x a)`.  When it maps a family of relations into
the ideal of a second one, it gives a linear map on the 2-morphisms that keeps vertical
composition and exchanges the two whiskerings.

* `FoamCat.mirrorCell`: the map on spans of diagrams.
* `FoamCat.IsMirror`: the hypotheses on `neg`, `mir` and `sgn`.
* `FoamCat.IsMirror.mirrorMap`: the map on 2-morphisms.
* `FoamCat.reverseHom`: the map on 1-morphisms.
-/

universe u₁ u₂ u₃ u₄

open CategoryTheory PresentedBicategory

open scoped Bicategory

namespace FoamCat

variable {X : Type u₁} {L : Type u₂} {G : Type u₃}

section MirrorCell

variable (k : Type u₄) [CommRing k] (mir : G → G) (sgn : G → k)

/-- Diagrams read from right to left, with every generator `g` replaced by `mir g` times the
scalar `sgn g`. -/
def mirrorCell : PreCell k L G →ₐ[k] PreCell k L G :=
  FreeAlgebra.lift k fun l : Layer L G =>
    sgn l.2.1 • FreeAlgebra.ι k ((l.2.2.reverse, mir l.2.1, l.1.reverse) : Layer L G)

variable {k mir sgn}

/-- The mirror image of a layer. -/
@[simp]
theorem mirrorCell_ι (l : Layer L G) :
    mirrorCell k mir sgn (FreeAlgebra.ι k l) =
      sgn l.2.1 • FreeAlgebra.ι k ((l.2.2.reverse, mir l.2.1, l.1.reverse) : Layer L G) := by
  simp [mirrorCell]

/-- Words written on the two sides of a diagram change places. -/
theorem mirrorCell_whisk (u v : List L) (m : PreCell k L G) :
    mirrorCell k mir sgn (whisk k u v m) =
      whisk k v.reverse u.reverse (mirrorCell k mir sgn m) := by
  have h : (mirrorCell k mir sgn).comp (whisk k u v) =
      (whisk k v.reverse u.reverse).comp (mirrorCell k mir sgn) := by
    apply FreeAlgebra.hom_ext
    funext l
    simp
  exact DFunLike.congr_fun h m

/-- The mirror image keeps degrees when `mir` does. -/
theorem mirrorCell_mem_homogeneousPart {gdeg : G → ℤ} (hdeg : ∀ g, gdeg (mir g) = gdeg g)
    {n : ℤ} {m : PreCell k L G} (hm : m ∈ PreCell.homogeneousPart k gdeg n) :
    mirrorCell k mir sgn m ∈ PreCell.homogeneousPart k gdeg n := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, rfl, rfl⟩ := hm
    induction d with
    | nil => simpa using one_mem_homogeneousPart
    | cons l d ih =>
      rw [List.map_cons, List.prod_cons, map_mul, mirrorCell_ι, smul_mul_assoc]
      exact Submodule.smul_mem _ _ (mem_homogeneousPart_of_eq
        (mul_mem_homogeneousPart (ι_mem_homogeneousPart _) ih) (by rw [layersDeg_cons, hdeg]))
  | zero => simp
  | add m m' _ _ ih ih' => rw [map_add]; exact add_mem ih ih'
  | smul c m _ ih => rw [map_smul]; exact Submodule.smul_mem _ _ ih

end MirrorCell

variable {k : Type u₄} [CommRing k] {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  {R R' : X → List L → List L → Set (PreCell k L G)} {neg : X → X} {mir : G → G} {sgn : G → k}

/-- A span of diagrams between two words with different targets is zero. -/
theorem eq_zero_of_mem_cells_of_ne {a : X} {x y : List L} {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a x y) (h : wordAct act x a ≠ wordAct act y a) : m = 0 := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    exact absurd hd.wordAct_eq h
  | zero => rfl
  | add m m' _ _ ih ih' => rw [ih, ih', add_zero]
  | smul c m _ ih => rw [ih, smul_zero]

/-- The reversed word leads from the image of the target back to the image of the source. -/
theorem wordAct_reverse (hneg : ∀ l x, act l (neg (act l x)) = neg x) (w : List L) (a : X) :
    wordAct act w.reverse (neg (wordAct act w a)) = neg a := by
  induction w generalizing a with
  | nil => rfl
  | cons l w ih =>
    rw [List.reverse_cons, wordAct_append, wordAct_cons, wordAct_cons, wordAct_nil, hneg, ih]

variable (k act reg dom cod R R' neg mir sgn) in
/-- `mir` reverses the words and maps the first relations to the second ones. -/
structure IsMirror : Prop where
  /-- A letter leads from the image of its target to the image of its source. -/
  act_neg : ∀ l x, act l (neg (act l x)) = neg x
  /-- The image lives over the image of the object on the left. -/
  reg_eq : ∀ g, reg (mir g) = neg (wordAct act (dom g) (reg g))
  /-- The source of the image is the reversed source. -/
  dom_eq : ∀ g, dom (mir g) = (dom g).reverse
  /-- The target of the image is the reversed target. -/
  cod_eq : ∀ g, cod (mir g) = (cod g).reverse
  /-- The relations go to relations. -/
  rel : ∀ a x y ρ, ρ ∈ R a x y → ρ ∈ cells k act reg dom cod a x y →
    mirrorCell k mir sgn ρ ∈
      ideal k act reg dom cod R' (neg (wordAct act x a)) x.reverse y.reverse

namespace IsMirror

variable (h : IsMirror k act reg dom cod R R' neg mir sgn)
include h

/-- The mirror image of a diagram is a diagram between the reversed words. -/
theorem isDiag {a : X} {x y : List L} {d : List (Layer L G)}
    (hd : IsDiag act reg dom cod a x y d) :
    IsDiag act reg dom cod (neg (wordAct act x a)) x.reverse y.reverse
      (d.map fun l => (l.2.2.reverse, mir l.2.1, l.1.reverse)) := by
  induction d generalizing x with
  | nil =>
    rw [isDiag_nil_iff] at hd
    subst hd
    exact isDiag_nil _ _
  | cons l d ih =>
    obtain ⟨h1, h2, h3, h4⟩ := hd
    subst h3
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.append_assoc, wordAct_append, wordAct_reverse h.act_neg, wordAct_append, ← h1,
        h.reg_eq]
    · rw [h.reg_eq, h.dom_eq, h.cod_eq, wordAct_reverse h.act_neg, h2,
        wordAct_reverse h.act_neg]
    · simp [h.dom_eq, List.append_assoc]
    · have e : wordAct act (l.1 ++ dom l.2.1 ++ l.2.2) a =
          wordAct act (l.1 ++ cod l.2.1 ++ l.2.2) a := by
        rw [List.append_assoc, List.append_assoc, wordAct_append, wordAct_append, wordAct_append,
          wordAct_append, ← h1, h2]
      have h5 := ih h4
      rw [← e] at h5
      simpa [h.cod_eq, List.append_assoc] using h5

/-- The mirror image of a span of diagrams is one between the reversed words. -/
theorem mem_cells {a : X} {x y : List L} {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a x y) :
    mirrorCell k mir sgn m ∈
      cells k act reg dom cod (neg (wordAct act x a)) x.reverse y.reverse := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    have key : ∀ d : List (Layer L G), ∃ r : k,
        mirrorCell k mir sgn (d.map (FreeAlgebra.ι k)).prod =
          r • ((d.map fun l => ((l.2.2.reverse, mir l.2.1, l.1.reverse) : Layer L G)).map
            (FreeAlgebra.ι k)).prod := by
      intro d
      induction d with
      | nil => exact ⟨1, by simp⟩
      | cons l d ih =>
        obtain ⟨r, hr⟩ := ih
        refine ⟨r * sgn l.2.1, ?_⟩
        rw [List.map_cons, List.prod_cons, map_mul, mirrorCell_ι, hr, List.map_cons,
          List.map_cons, List.prod_cons, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm r]
    obtain ⟨r, hr⟩ := key d
    rw [hr]
    exact Submodule.smul_mem _ _ (prod_mem_cells (h.isDiag hd))
  | zero => simp
  | add m m' _ _ ih ih' => rw [map_add]; exact add_mem ih ih'
  | smul c m _ ih => rw [map_smul]; exact Submodule.smul_mem _ _ ih

/-- The mirror image of an interchange element is a multiple of one. -/
theorem exch_mem_ideal {a : X} {x y : List L} {m : PreCell k L G}
    (hm : m ∈ exch k act reg dom cod a x y) :
    mirrorCell k mir sgn m ∈
      ideal k act reg dom cod R' (neg (wordAct act x a)) x.reverse y.reverse := by
  obtain ⟨p, g, q, g', r, h1, h2, rfl⟩ := hm
  have key := mem_ideal_of_mem_exch (R := R') (a := neg (wordAct act x a)) (x := x.reverse)
    (y := y.reverse) (k := k) (act := act) (reg := reg) (dom := dom) (cod := cod) ⟨r.reverse,
        mir g', q.reverse, mir g, p.reverse,
      by simpa [h.dom_eq, h.cod_eq, List.append_assoc] using h.isDiag h2,
      by simpa [h.dom_eq, h.cod_eq, List.append_assoc] using h.isDiag h1, rfl⟩
  convert Submodule.smul_mem _ (-(sgn g * sgn g')) key using 1
  simp [h.dom_eq, h.cod_eq, List.append_assoc, smul_sub, smul_smul,
    mul_comm (sgn g')]
  abel

/-- The mirror image maps relations to relations. -/
theorem mem_ideal {a : X} {x y : List L} {m : PreCell k L G}
    (hm : m ∈ ideal k act reg dom cod R a x y) :
    mirrorCell k mir sgn m ∈
      ideal k act reg dom cod R' (neg (wordAct act x a)) x.reverse y.reverse := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨u, v, x', y', ρ, α, β, hρR, hρ, hα, hβ, rfl⟩ := hm
    by_cases he : wordAct act x a = wordAct act (u ++ x' ++ v) a
    swap
    · simp [eq_zero_of_mem_cells_of_ne hα he]
    by_cases he' : wordAct act x' (wordAct act v a) = wordAct act y' (wordAct act v a)
    swap
    · simp [eq_zero_of_mem_cells_of_ne hρ he']
    have hρ' : mirrorCell k mir sgn ρ ∈ ideal k act reg dom cod R'
        (neg (wordAct act x' (wordAct act v a))) x'.reverse y'.reverse :=
      hρR.elim (fun h' => h.rel _ _ _ _ h' hρ) h.exch_mem_ideal
    have hbase : wordAct act u.reverse (neg (wordAct act x a)) =
        neg (wordAct act x' (wordAct act v a)) := by
      rw [he, List.append_assoc, wordAct_append, wordAct_reverse h.act_neg, wordAct_append]
    have he'' : wordAct act (u ++ y' ++ v) a = wordAct act x a := by
      rw [he, List.append_assoc, List.append_assoc, wordAct_append, wordAct_append, wordAct_append,
        wordAct_append, he']
    have hβ' := h.mem_cells hβ
    rw [he''] at hβ'
    rw [← hbase] at hρ'
    have hw := whisk_mem_ideal (a := neg (wordAct act x a)) v.reverse u.reverse hρ'
    have hα' := h.mem_cells hα
    rw [map_mul, map_mul, mirrorCell_whisk]
    refine mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' ?_ hw) ?_
    · simpa [List.append_assoc] using hα'
    · simpa [List.append_assoc] using hβ'
  | zero => simp
  | add m m' _ _ ih ih' => rw [map_add]; exact add_mem ih ih'
  | smul c m _ ih => rw [map_smul]; exact Submodule.smul_mem _ _ ih

/-- The mirror image of a span of diagrams, over a named object. -/
theorem mem_cells_of_eq {a b : X} {x y : List L} (hb : neg (wordAct act x a) = b)
    {m : PreCell k L G} (hm : m ∈ cells k act reg dom cod a x y) :
    mirrorCell k mir sgn m ∈ cells k act reg dom cod b x.reverse y.reverse :=
  hb ▸ h.mem_cells hm

/-- The map on 2-morphisms. -/
def mirrorMap {a b : X} {x : List L} (hb : neg (wordAct act x a) = b) (y : List L) :
    Hom₂ k act reg dom cod R a x y →ₗ[k] Hom₂ k act reg dom cod R' b x.reverse y.reverse :=
  Submodule.mapQ _ _
    ((mirrorCell k mir sgn).toLinearMap.restrict fun _ hm => h.mem_cells_of_eq hb hm)
    fun _ hm => show mirrorCell k mir sgn _ ∈ ideal k act reg dom cod R' b x.reverse y.reverse
      from hb ▸ h.mem_ideal hm

end IsMirror

/-- The 1-morphism of the reversed word. -/
def reverseHom (hneg : ∀ l x, act l (neg (act l x)) = neg x)
    {a b : PresentedBicategory k act reg dom cod R} (f : a ⟶ b) :
    (mk (neg b.as) : PresentedBicategory k act reg dom cod R') ⟶ mk (neg a.as) :=
  homMk f.1.reverse ((congrArg (wordAct act f.1.reverse) (congrArg neg f.2.symm)).trans
    (wordAct_reverse hneg f.1 a.as))

/-- The reversed word of a composite is the composite in the opposite order. -/
theorem reverseHom_comp (hneg : ∀ l x, act l (neg (act l x)) = neg x)
    {a b d : PresentedBicategory k act reg dom cod R} (f : a ⟶ b) (g : b ⟶ d) :
    reverseHom (R' := R') hneg (f ≫ g) = reverseHom hneg g ≫ reverseHom hneg f :=
  Subtype.ext List.reverse_append

namespace IsMirror

variable (h : IsMirror k act reg dom cod R R' neg mir sgn)
  {a b d : PresentedBicategory k act reg dom cod R} {f g f' : a ⟶ b}
include h

/-- The linear map on the 2-morphisms between two 1-morphisms. -/
def homMap :
    (f ⟶ g) →ₗ[k] ((reverseHom h.act_neg f :
      (PresentedBicategory.mk (neg b.as) : PresentedBicategory k act reg dom cod R') ⟶
          PresentedBicategory.mk (neg a.as)) ⟶
        reverseHom h.act_neg g) :=
  h.mirrorMap (b := neg b.as) (congrArg neg f.2) g.1

/-- The map on a class. -/
theorem homMap_cell (m : PreCell k L G) (hm : m ∈ cells k act reg dom cod a.as f.1 g.1) :
    h.homMap (cell f g m hm) = cell (reverseHom h.act_neg f) (reverseHom h.act_neg g)
      (mirrorCell k mir sgn m) (h.mem_cells_of_eq (congrArg neg f.2) hm) :=
  rfl

/-- Identities go to identities. -/
theorem homMap_id (f : a ⟶ b) : h.homMap (𝟙 f) = 𝟙 (reverseHom h.act_neg f) :=
  Hom₂.mk_congr (map_one (mirrorCell k mir sgn))

/-- Vertical composition is kept. -/
theorem homMap_comp (x : f ⟶ g) (y : g ⟶ f') :
    h.homMap (x ≫ y) = h.homMap x ≫ h.homMap y := by
  obtain ⟨m, hm, rfl⟩ := exists_cell x
  obtain ⟨n, hn, rfl⟩ := exists_cell y
  exact Hom₂.mk_congr (map_mul (mirrorCell k mir sgn) m n)

/-- Whiskering on the left becomes whiskering on the right. -/
theorem homMap_whiskerLeft (p : d ⟶ a) (x : f ⟶ g) :
    h.homMap (p ◁ x) = eqToHom (reverseHom_comp h.act_neg p f) ≫
      (h.homMap x ▷ reverseHom h.act_neg p) ≫
        eqToHom (reverseHom_comp h.act_neg p g).symm := by
  obtain ⟨m, hm, rfl⟩ := exists_cell x
  rw [eqToHom_eq_mk, eqToHom_eq_mk]
  refine Hom₂.mk_congr ?_
  show mirrorCell k mir sgn (whisk k [] p.1 m) =
    1 * (whisk k p.1.reverse [] (mirrorCell k mir sgn m) * 1)
  rw [mirrorCell_whisk, List.reverse_nil, one_mul, mul_one]

/-- Whiskering on the right becomes whiskering on the left. -/
theorem homMap_whiskerRight (x : f ⟶ g) (p : b ⟶ d) :
    h.homMap (x ▷ p) = eqToHom (reverseHom_comp h.act_neg f p) ≫
      (reverseHom h.act_neg p ◁ h.homMap x) ≫
        eqToHom (reverseHom_comp h.act_neg g p).symm := by
  obtain ⟨m, hm, rfl⟩ := exists_cell x
  rw [eqToHom_eq_mk, eqToHom_eq_mk]
  refine Hom₂.mk_congr ?_
  show mirrorCell k mir sgn (whisk k p.1 [] m) =
    1 * (whisk k [] p.1.reverse (mirrorCell k mir sgn m) * 1)
  rw [mirrorCell_whisk, List.reverse_nil, one_mul, mul_one]

end IsMirror

end FoamCat
