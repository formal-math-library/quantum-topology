/-
The foams that a foamation assigns to combinations of diagrams.
-/
import Canon.Lemmas.FurtherTheory.Foamation.Generators
import Canon.Lemmas.FoamCategories.Foamation.Rungs

/-!
# Images of diagrams under a foamation

A foamation is fixed on generators up to the isomorphisms of its values on words with ladders.
Being the foam of a combination of diagrams in this sense is preserved by composites, linear
combinations and writing words on the sides, so every foam assigned to a diagram is found from
those of its generators.

* `FoamCat.FoamationIso`: the isomorphisms of the values on words with ladders.
* `FoamCat.IsCoherent`: their compatibility with identities and composition.
* `FoamCat.IsImage`: a foam assigned to a combination of diagrams.
* `FoamCat.IsImage.mul`, `FoamCat.IsImage.smul_add`, `FoamCat.IsImage.whiskRight`,
  `FoamCat.IsImage.whiskLeft`: the closure properties.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

section Degree

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The components of a combination of diagrams are homogeneous. -/
theorem proj_mem_homogeneousPart {X L G : Type*} {act : L → X → X} {reg : G → X}
    {dom cod : G → List L} {gdeg : G → ℤ} {a : X} {x y : List L} {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a x y) (d : ℤ) :
    proj k gdeg d m ∈ PreCell.homogeneousPart k gdeg d := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨l, -, rfl⟩ := hm
    rw [proj_of_mem (prod_mem_homogeneousPart l)]
    split_ifs with h
    · exact h.symm ▸ prod_mem_homogeneousPart l
    · exact zero_mem _
  | zero => simp
  | add m m' _ _ ih ih' =>
    rw [map_add]
    exact add_mem ih ih'
  | smul c m _ ih =>
    rw [map_smul]
    exact Submodule.smul_mem _ _ ih

/-- A combination whose class has degree `d` differs from its component of degree `d` by a
relation. -/
theorem sub_proj_mem_ideal_of_mem_deg {a b : NFoamDiagrams k n} {f g : a ⟶ b} {ρ : FoamCell k}
    {d : ℤ} (hρ : ρ ∈ FoamTwoCategory.cellsBetween f g)
    (hd : FoamTwoCategory.foam f g ρ ∈ Grading.deg f g d) :
    ρ - proj k FoamGen.degree d ρ ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod
      (foamRel k n) (eraseObject (FoamTwoCategory.label a)) (FoamTwoCategory.word f)
      (FoamTwoCategory.word g) := by
  rw [FoamTwoCategory.foam_eq_mk hρ] at hd
  obtain ⟨σ, hσ, hσd, hσe⟩ := Hom₂.mem_degree_iff.1 hd
  have h := (Hom₂.mk_eq_mk_iff (hm := hσ) (hm' := hρ)).1 hσe
  have hp := proj_mem_ideal FoamGen.degree (fun o x y τ hτ _ =>
    (FoamHomogeneous.foamRel_homogeneous o x y τ hτ).imp fun _ hd => hd.mem) h d
  rw [map_sub, proj_of_mem hσd, if_pos rfl] at hp
  have := sub_mem hp h
  rwa [sub_sub_sub_cancel_left] at this

end Degree

variable {k : Type u} [CommRing k] {n m : ℕ}
  (Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n))

/-- Isomorphisms of the values of `Φ` on shifted words with the sums of their ladders. -/
abbrev FoamationIso : Type _ :=
  ∀ (w : List (Letter (Fin (m - 1)))) (lam mu : Fin m → ℤ)
    (hw : wordAct (act (glRoot m)) w lam = mu) (t : ℤ),
    Φ.map (glWord k w lam mu hw t) ≅
      webSum (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu)) (rungWord n w lam) t

variable {Φ}

/-- The isomorphisms are compatible with composition and have on generators the foams that a
foamation prescribes. -/
structure IsCoherent (ι : FoamationIso Φ) : Prop where
  /-- A weight goes to its sequence or to the zero object. -/
  obj_weight : ∀ lam, Φ.obj (glWeight k lam) = foamObj k n lam
  /-- The maps on 2-morphisms are linear. -/
  linear : ∀ {x y : CategorifiedGl k m} {F G : x ⟶ y} (r : k) (η θ ψ : F ⟶ G),
    (∀ p q, (ψ p q).1 = r • (η p q).1 + (θ p q).1) →
      ∀ p q, (Φ.map₂ ψ p q).1 = r • (Φ.map₂ η p q).1 + (Φ.map₂ θ p q).1
  /-- Compatibility with composition. -/
  comp : ∀ w v lam mu nu (hw : wordAct (act (glRoot m)) w lam = mu)
      (hv : wordAct (act (glRoot m)) v mu = nu) (s t : ℤ),
    (ι (v ++ w) lam nu (wordAct_append_of_eq hw hv) (s + t)).inv ≫
      Φ.map₂ (glMatrix 1 (glWord k (v ++ w) lam nu (wordAct_append_of_eq hw hv) (s + t))
        (glWord k w lam mu hw s ≫ glWord k v mu nu hv t)) ≫
      (Φ.mapComp (glWord k w lam mu hw s) (glWord k v mu nu hv t)).hom ≫
        (ι w lam mu hw s).hom ▷ Φ.map (glWord k v mu nu hv t) ≫
          webSum (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu)) (rungWord n w lam) s ◁
            (ι v mu nu hv t).hom =
      foamMatrix 1 (webSum _ _ (rungWord n (v ++ w) lam) (s + t))
        (webSum _ _ (rungWord n w lam) s ≫ webSum _ _ (rungWord n v mu) t)
  /-- The foams of the generators. -/
  gen : ∀ (g : Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ)))
      (mu : Fin m → ℤ)
      (hd : wordAct (act (glRoot m)) (g.dom leftDom) (g.reg leftReg) = mu)
      (hc : wordAct (act (glRoot m)) (g.cod leftCod) (g.reg leftReg) = mu) (s t : ℤ),
    (ι (g.dom leftDom) (g.reg leftReg) mu hd s).inv ≫
      Φ.map₂ (glMatrix (FreeAlgebra.ι k ([], g, [])) (glWord k _ _ mu hd s)
        (glWord k _ _ mu hc t)) ≫
        (ι (g.cod leftCod) (g.reg leftReg) mu hc t).hom =
      foamMatrix (generatorFoam k g) _ _

/-- A foamation has such isomorphisms. -/
theorem IsFoamation.exists_isCoherent (hΦ : IsFoamation n Φ) :
    ∃ ι : FoamationIso Φ, IsCoherent ι := by
  obtain ⟨ι, -, h₂, h₃⟩ := hΦ.images
  exact ⟨ι, hΦ.obj_weight, hΦ.map₂_linear, h₂, fun g mu hd hc s t =>
    (FurtherTheory.Foamation.conj_generator_iff hΦ.map₂_linear g _ _).1 (h₃ g mu hd hc s t)⟩

/-- The combinations of foams between the ladders of two words, seen from the image of a
weight. -/
abbrev imageCells (Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)) (lam : Fin m → ℤ)
    (x y : List (Letter (Fin (m - 1)))) : Submodule k (FoamCell k) :=
  cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod
    (eraseObject (FoamTwoCategory.label (underObj (Φ.obj (glWeight k lam)))))
    (rungWord n x lam) (rungWord n y lam)

variable {ι : FoamationIso Φ} {lam mu nu : Fin m → ℤ} {x y z v : List (Letter (Fin (m - 1)))}
  {hx : wordAct (act (glRoot m)) x lam = mu} {hy : wordAct (act (glRoot m)) y lam = mu}
  {hz : wordAct (act (glRoot m)) z lam = mu} {s s' s'' t : ℤ} {γ δ : GlCell k m}
  {ρ σ : FoamCell k}

/-- `ρ` is the foam that `Φ` assigns, up to the isomorphisms `ι`, to the combination `γ` of
diagrams from `x{s}` to `y{s'}`. -/
def IsImage (ι : FoamationIso Φ) (lam mu : Fin m → ℤ) (x y : List (Letter (Fin (m - 1))))
    (hx : wordAct (act (glRoot m)) x lam = mu) (hy : wordAct (act (glRoot m)) y lam = mu)
    (s s' : ℤ) (γ : GlCell k m) (ρ : FoamCell k) : Prop :=
  ρ ∈ imageCells Φ lam x y ∧ ρ ∈ PreCell.homogeneousPart k FoamGen.degree (s - s') ∧
    (ι x lam mu hx s).inv ≫
      Φ.map₂ (glMatrix γ (glWord k x lam mu hx s) (glWord k y lam mu hy s')) ≫
        (ι y lam mu hy s').hom =
      foamMatrix ρ (webSum _ _ (rungWord n x lam) s) (webSum _ _ (rungWord n y lam) s')

/-- The empty foam is the image of the empty diagram. -/
theorem isImage_one (ι : FoamationIso Φ) (hx : wordAct (act (glRoot m)) x lam = mu) (s : ℤ) :
    IsImage ι lam mu x x hx hx s s 1 1 := by
  refine ⟨one_mem_cells _ _, one_mem_homogeneousPart_sub s, ?_⟩
  rw [glMatrix_one hx, Φ.map₂_id, Category.id_comp, Iso.inv_hom_id, foamMatrix_one]

/-- The matrix of the zero foam has zero entries. -/
theorem foamMatrix_zero_apply {a b : NFoam k n} {w w' : List WebStep} {s s' : ℤ}
    (p : (webSum a b w s).ι) (q : (webSum a b w' s').ι) :
    (foamMatrix 0 (webSum a b w s) (webSum a b w' s') p q).1 = 0 := by
  have hw := leadsTo_of_index p
  have hw' := leadsTo_of_index q
  revert p q
  rw [webSum_of_leadsTo s hw, webSum_of_leadsTo s' hw']
  intro p q
  rw [foamMatrix_oneSum_apply (Submodule.zero_mem _) p q]
  exact FoamTwoCategory.foam_zero _ _

/-- The image of a generator, with its weight and words named, is a homogeneous combination
with the foam that a foamation prescribes. -/
theorem isImage_gen (hι : IsCoherent ι)
    {g : Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ))}
    (hreg : g.reg leftReg = lam) (hdom : g.dom leftDom = x) (hcod : g.cod leftCod = y)
    (hσ : σ ∈ imageCells Φ lam x y) (hσd : σ ∈ PreCell.homogeneousPart k FoamGen.degree (s - s'))
    (h : foamMatrix (generatorFoam k g)
        (webSum (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu)) (rungWord n x lam) s)
        (webSum (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu)) (rungWord n y lam) s') =
      foamMatrix σ (webSum (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu)) (rungWord n x lam) s)
        (webSum (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu)) (rungWord n y lam) s')) :
    IsImage ι lam mu x y hx hy s s' (FreeAlgebra.ι k ([], g, [])) σ := by
  subst hreg hdom hcod
  exact ⟨hσ, hσd, (hι.gen g mu hx hy s s').trans h⟩

/-- Composites of images are images of composites. -/
theorem IsImage.mul (h₁ : IsImage ι lam mu x y hx hy s s' γ ρ)
    (h₂ : IsImage ι lam mu y z hy hz s' s'' δ σ) (hγ : γ ∈ glCells k lam x y)
    (hγd : γ ∈ PreCell.homogeneousPart k (glDegree m) (s - s')) (hδ : δ ∈ glCells k lam y z)
    (hδd : δ ∈ PreCell.homogeneousPart k (glDegree m) (s' - s'')) :
    IsImage ι lam mu x z hx hz s s'' (γ * δ) (ρ * σ) := by
  refine ⟨mul_mem_cells h₁.1 h₂.1, ?_, ?_⟩
  · rw [← sub_add_sub_cancel s s' s'']
    exact mul_mem_homogeneousPart h₁.2.1 h₂.2.1
  rw [← foamMatrix_comp h₁.1 h₁.2.1 h₂.1 h₂.2.1, ← h₁.2.2, ← h₂.2.2,
    ← glMatrix_comp hx hy hz hγ hγd hδ hδd, Φ.map₂_comp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The relation of matrices of shifted 2-morphisms that `ψ = r • η + θ`, entry by entry, is
kept by composition with one matrix on each side. -/
theorem entry_smul_add_comp {a b : NFoam k n} {F F' G G' : a ⟶ b} (r : k) (α : F ⟶ F')
    (η θ ψ : F' ⟶ G') (β : G' ⟶ G)
    (h : ∀ p q, (ψ p q).1 = r • (η p q).1 + (θ p q).1) (p : F.ι) (q : G.ι) :
    ((α ≫ ψ ≫ β) p q).1 = r • ((α ≫ η ≫ β) p q).1 + ((α ≫ θ ≫ β) p q).1 := by
  have key : ∀ {F G H : a ⟶ b} (f : F ⟶ G) (g : G ⟶ H) (p : F.ι) (q : H.ι),
      ((f ≫ g) p q).1 = ∑ j, (f p j).1 ≫ (g j q).1 := fun f g p q => by
    exact AddSubmonoidClass.coe_finsetSum _ _
  simp only [key, h, Preadditive.add_comp, Linear.smul_comp, Preadditive.comp_sum,
    Finset.sum_add_distrib, Finset.smul_sum, Linear.comp_smul, Preadditive.comp_add]

/-- Linear combinations of images are images of linear combinations. -/
theorem IsImage.smul_add (hι : IsCoherent ι) (r : k)
    (h₁ : IsImage ι lam mu x y hx hy s s' γ ρ) (h₂ : IsImage ι lam mu x y hx hy s s' δ σ)
    (hγ : γ ∈ glCells k lam x y) (hγd : γ ∈ PreCell.homogeneousPart k (glDegree m) (s - s'))
    (hδ : δ ∈ glCells k lam x y) (hδd : δ ∈ PreCell.homogeneousPart k (glDegree m) (s - s')) :
    IsImage ι lam mu x y hx hy s s' (r • γ + δ) (r • ρ + σ) := by
  refine ⟨add_mem (Submodule.smul_mem _ r h₁.1) h₂.1,
    add_mem (Submodule.smul_mem _ r h₁.2.1) h₂.2.1, ?_⟩
  refine matrix_ext_of_index fun p q => ?_
  rw [foamMatrix_smul_add r h₁.1 h₁.2.1 h₂.1 h₂.2.1 p q, ← h₁.2.2, ← h₂.2.2]
  exact entry_smul_add_comp r _ _ _ _ _
    (hι.linear r _ _ _ (glMatrix_smul_add hx hy r hγ hγd hδ hδd)) p q

/-- The diagram `1` between a word and the composite of its parts is invertible. -/
theorem exists_inv_glMatrix_one {w : List (Letter (Fin (m - 1)))}
    (hw : wordAct (act (glRoot m)) w lam = mu) (hv : wordAct (act (glRoot m)) v mu = nu)
    (s t : ℤ) :
    IsIso (glMatrix 1 (glWord k (v ++ w) lam nu (wordAct_append_of_eq hw hv) (s + t))
      (glWord k w lam mu hw s ≫ glWord k v mu nu hv t)) := by
  have h₁ : (1 : GlCell k m) ∈ PreCell.homogeneousPart k (glDegree m) (s + t - (s + t)) :=
    (sub_self (s + t)).symm ▸ one_mem_homogeneousPart
  have hc : (1 : GlCell k m) ∈ glCells k lam (v ++ w) (v ++ w) := one_mem_cells _ _
  let d := glHom k (v ++ w) lam nu (wordAct_append_of_eq hw hv)
  let e := glHom k w lam mu hw ≫ glHom k v mu nu hv
  refine ⟨glMatrix 1 _ _, ?_, ?_⟩
  · refine Mat_.hom_ext _ _ fun p q => Subtype.ext ?_
    refine (comp_apply_oneSum_comp _ _ p q).trans ?_
    refine Eq.trans ?_ (oneSum_id_apply _ p q).symm
    refine ((congrArg₂ CategoryStruct.comp
      (glMatrix_oneSum_one_comp_apply (f := d) (g := glHom k w lam mu hw)
        (e := glHom k v mu nu hv) rfl p _)
      ((congrArg Subtype.val (dif_pos (glDiagram_spec (f := e) (g := d) hc h₁).2)).trans
        (glDiagram_spec (f := e) (g := d) hc h₁).1)).trans ?_)
    exact (cell_comp_cell (f := d) (g := e) (h := d) hc hc).trans
      ((cell_congr (one_mul 1)).trans (id_eq_cell d).symm)
  · refine Mat_.hom_ext _ _ fun p q => Subtype.ext ?_
    refine (comp_apply_oneSum _ _ p q).trans ?_
    refine ((congrArg₂ CategoryStruct.comp
      ((congrArg Subtype.val (dif_pos (glDiagram_spec (f := e) (g := d) hc h₁).2)).trans
        (glDiagram_spec (f := e) (g := d) hc h₁).1)
      (glMatrix_oneSum_one_comp_apply (f := d) (g := glHom k w lam mu hw)
        (e := glHom k v mu nu hv) rfl _ q)).trans ?_)
    obtain ⟨⟨⟩, ⟨⟩⟩ := p
    obtain ⟨⟨⟩, ⟨⟩⟩ := q
    exact ((cell_comp_cell (f := e) (g := d) (h := e) hc hc).trans
      ((cell_congr (one_mul 1)).trans (id_eq_cell e).symm)).trans
        (congrArg Subtype.val (Mat_.id_apply_self
          (glWord k w lam mu hw s ≫ glWord k v mu nu hv t : Mat_ _)
          (PUnit.unit, PUnit.unit))).symm

/-- Writing a word on the left of a diagram writes its ladder on the left of its image. -/
theorem IsImage.whiskRight (hι : IsCoherent ι) (h : IsImage ι lam mu x y hx hy s s' γ ρ)
    (hv : wordAct (act (glRoot m)) v mu = nu) (hγ : γ ∈ glCells k lam x y)
    (hγd : γ ∈ PreCell.homogeneousPart k (glDegree m) (s - s')) :
    IsImage ι lam nu (v ++ x) (v ++ y) (wordAct_append_of_eq hx hv) (wordAct_append_of_eq hy hv)
      (s + t) (s' + t) (whisk k v [] γ) (whisk k (rungWord n v mu) [] ρ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [imageCells, rungWord_append, rungWord_append, hx, hy]
    exact whisk_left_mem_cells _ h.1
  · rw [show s + t - (s' + t) = s - s' by ring]
    exact whisk_mem_homogeneousPart _ _ h.2.1
  have key := congrArg Φ.map₂ (glMatrix_one_comp_whiskerRight hx hy (t := t) hv hγ hγd)
  rw [Φ.map₂_comp, Φ.map₂_comp, Φ.map₂_whisker_right] at key
  have := exists_inv_glMatrix_one (k := k) hy hv s' t
  have cx := hι.comp x v lam mu nu hx hv s t
  have cy := hι.comp y v lam mu nu hy hv s' t
  have hfoam := foamMatrix_one_comp_whiskerRight (c := Φ.obj (glWeight k nu))
    (b := Φ.obj (glWeight k mu)) (v := rungWord n v mu) (t := t) h.1 h.2.1
  rw [← rungWord_append_of_eq n hx, ← rungWord_append_of_eq n hy, ← cy, ← cx] at hfoam
  rw [← cancel_mono ((ι (v ++ y) lam nu (wordAct_append_of_eq hy hv) (s' + t)).inv ≫
      Φ.map₂ (glMatrix 1 (glWord k (v ++ y) lam nu (wordAct_append_of_eq hy hv) (s' + t))
        (glWord k y lam mu hy s' ≫ glWord k v mu nu hv t)) ≫
      (Φ.mapComp (glWord k y lam mu hy s') (glWord k v mu nu hv t)).hom ≫
        (ι y lam mu hy s').hom ▷ Φ.map (glWord k v mu nu hv t) ≫
          webSum (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu)) (rungWord n y lam) s' ◁
            (ι v mu nu hv t).hom), ← hfoam, ← h.2.2]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight]
  rw [← reassoc_of% key]
  simp only [Iso.inv_hom_id_assoc]
  rw [whisker_exchange_assoc, whisker_exchange_assoc, whisker_exchange,
    hom_inv_whiskerRight_assoc]

/-- The ladder of a word leads from the image of its weight to that of the weight after it or
to the zero object. -/
theorem IsCoherent.wordAct_rungWord (hι : IsCoherent ι) (w : List (Letter (Fin (m - 1))))
    (hw : wordAct (act (glRoot m)) w lam = mu) :
    wordAct (webAct n) (rungWord n w lam)
        (eraseObject (FoamTwoCategory.label (underObj (Φ.obj (glWeight k lam))))) = none ∨
      wordAct (webAct n) (rungWord n w lam)
          (eraseObject (FoamTwoCategory.label (underObj (Φ.obj (glWeight k lam))))) =
        eraseObject (FoamTwoCategory.label (underObj (Φ.obj (glWeight k mu)))) := by
  subst hw
  rw [hι.obj_weight, hι.obj_weight]
  simp only [FoamTwoCategory.label, eraseObject_foamObj]
  exact FoamCat.wordAct_rungWord n w lam

open scoped Classical in
/-- Writing a word on the right of a diagram writes its ladder on the right of its image. -/
theorem IsImage.whiskLeft (hι : IsCoherent ι) (h : IsImage ι lam mu x y hx hy s s' γ ρ)
    (hv : wordAct (act (glRoot m)) v nu = lam) (hγ : γ ∈ glCells k lam x y)
    (hγd : γ ∈ PreCell.homogeneousPart k (glDegree m) (s - s')) :
    IsImage ι nu mu (x ++ v) (y ++ v) (wordAct_append_of_eq hv hx) (wordAct_append_of_eq hv hy)
      (t + s) (t + s') (whisk k [] v γ)
      (if wordAct (webAct n) (rungWord n v nu)
            (eraseObject (FoamTwoCategory.label (underObj (Φ.obj (glWeight k nu))))) =
          eraseObject (FoamTwoCategory.label (underObj (Φ.obj (glWeight k lam))))
        then whisk k [] (rungWord n v nu) ρ else 0) := by
  split_ifs with hlead
  swap
  · refine ⟨zero_mem _, zero_mem _, matrix_ext_of_index fun p => ?_⟩
    have hp := leadsTo_of_index p
    rw [LeadsTo, rungWord_append_of_eq n hv, wordAct_append,
      (hι.wordAct_rungWord v hv).resolve_right hlead, wordAct_webAct_none] at hp
    exact absurd hp.1.symm hp.2
  refine ⟨?_, ?_, ?_⟩
  · rw [imageCells, rungWord_append_of_eq n hv, rungWord_append_of_eq n hv]
    exact whisk_right_mem_cells _ hlead h.1
  · rw [show t + s - (t + s') = s - s' by ring]
    exact whisk_mem_homogeneousPart _ _ h.2.1
  have key := congrArg Φ.map₂ (glMatrix_one_comp_whiskerLeft hx hy (s := t) hv hγ hγd)
  rw [Φ.map₂_comp, Φ.map₂_comp, Φ.map₂_whisker_left] at key
  have := exists_inv_glMatrix_one (k := k) hv hy t s'
  have cx := hι.comp v x nu lam mu hv hx t s
  have cy := hι.comp v y nu lam mu hv hy t s'
  have hfoam := foamMatrix_one_comp_whiskerLeft (a := Φ.obj (glWeight k nu))
    (c := Φ.obj (glWeight k mu)) (w := rungWord n v nu) (s := t) h.1 h.2.1
  rw [← rungWord_append_of_eq n hv, ← rungWord_append_of_eq n hv, ← cy, ← cx] at hfoam
  rw [← cancel_mono ((ι (y ++ v) nu mu (wordAct_append_of_eq hv hy) (t + s')).inv ≫
      Φ.map₂ (glMatrix 1 (glWord k (y ++ v) nu mu (wordAct_append_of_eq hv hy) (t + s'))
        (glWord k v nu lam hv t ≫ glWord k y lam mu hy s')) ≫
      (Φ.mapComp (glWord k v nu lam hv t) (glWord k y lam mu hy s')).hom ≫
        (ι v nu lam hv t).hom ▷ Φ.map (glWord k y lam mu hy s') ≫
          webSum (Φ.obj (glWeight k nu)) (Φ.obj (glWeight k lam)) (rungWord n v nu) t ◁
            (ι y lam mu hy s').hom), ← hfoam, ← h.2.2]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_comp]
  rw [← reassoc_of% key]
  simp only [Iso.inv_hom_id_assoc]
  rw [whisker_exchange_assoc, whiskerLeft_hom_inv_assoc]

/-- The zero foam is the image of the zero diagram. -/
theorem isImage_zero (hι : IsCoherent ι) (hx : wordAct (act (glRoot m)) x lam = mu)
    (hy : wordAct (act (glRoot m)) y lam = mu) (s s' : ℤ) :
    IsImage ι lam mu x y hx hy s s' 0 0 := by
  refine ⟨zero_mem _, zero_mem _, matrix_ext_of_index fun p q => ?_⟩
  have hη : ∀ p q, (Φ.map₂ (glMatrix 0 (glWord k x lam mu hx s) (glWord k y lam mu hy s')) p q).1 =
      0 := fun p q => by
    have h := hι.linear 1 _ _ _ (fun p q => glMatrix_smul_add hx hy (1 : k) (γ := 0) (δ := 0)
      (s := s) (s' := s') (zero_mem _) (zero_mem _) (zero_mem _) (zero_mem _) p q) p q
    simp only [smul_zero, add_zero, one_smul] at h
    exact left_eq_add.1 h
  have h := entry_smul_add_comp (1 : k) (ι x lam mu hx s).inv
    (Φ.map₂ (glMatrix 0 (glWord k x lam mu hx s) (glWord k y lam mu hy s')))
    (Φ.map₂ (glMatrix 0 (glWord k x lam mu hx s) (glWord k y lam mu hy s')))
    (Φ.map₂ (glMatrix 0 (glWord k x lam mu hx s) (glWord k y lam mu hy s')))
    (ι y lam mu hy s').hom (fun p q => by rw [hη, one_smul, add_zero]) p q
  rw [one_smul] at h
  rw [left_eq_add.1 h, foamMatrix_zero_apply p q]

end FoamCat
