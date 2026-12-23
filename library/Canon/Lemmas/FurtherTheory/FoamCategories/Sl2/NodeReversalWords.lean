/-
Words and diagrams of categorified quantum sl_m with the nodes counted from the other end.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.NodeReversalU
import Canon.Lemmas.FoamCategories.Sl2.SkewHoweWords

/-!
# Words and diagrams under the symmetry of `U̇_Q(sl_m)`

* `FurtherTheory.NodeReversal.map_word`: the image of a word.
* `FurtherTheory.NodeReversal.map₂_diagram`, `FurtherTheory.NodeReversal.map₂_generator`: the image
  of a diagram and of a generating diagram.
-/

open CategoryTheory Bicategory PresentedBicategory FoamCat FoamCat.Sl2

noncomputable section

namespace FurtherTheory.NodeReversal

variable {m : ℕ}

/-- A word goes to the word with its nodes counted from the other end. -/
theorem map_word (w : List (KacMoody.Letter (Fin (m - 1)))) (lam mu : Fin (m - 1) → ℤ)
    (hw : wordAct (KacMoody.act (slRoot m)) w lam = mu) (t : ℤ) :
    (onUdot m).map (UdotSl.word w lam mu hw t) =
      UdotSl.word (w.map letter) (lam ∘ Fin.rev) (mu ∘ Fin.rev)
        ((wordAct_letter w lam).trans (congrArg (· ∘ Fin.rev) hw)) t := by
  refine Idempotents.Karoubi.ext rfl ?_
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  exact (onSums m).map₂_id _

/-- A matrix of diagrams goes to that of their images. -/
theorem map₂_matrix {a b : CategorifiedSl ℤ m} {F G : a ⟶ b} {γ : SlCell m}
    (h : ∀ p q, γ ∈ uCells (FormalSums.as (C := Shifted (SlDiagrams ℤ m)) a).as.as
        (F.X p).1.1 (G.X q).1.1 ∧
      γ ∈ PreCell.homogeneousPart ℤ uDegree ((F.X p).2 - (G.X q).2)) :
    (onSums m).map₂ (SlDiagrams.matrix γ F G) =
      SlDiagrams.matrix (uReverse γ) ((onSums m).map F) ((onSums m).map G) := by
  funext p q
  obtain ⟨hc, e⟩ := rep_slMatrix (F := F) (G := G) (γ := γ) (fun p q => ⟨(h p q).1, (h p q).2⟩) p q
  obtain ⟨hc', e'⟩ := rep_slMatrix (F := (onSums m).map F) (G := (onSums m).map G)
    (γ := uReverse γ)
    (fun p q => ⟨uReverse_mem_cells (h p q).1, uReverse_mem_homogeneousPart (h p q).2⟩) p q
  exact Subtype.ext ((congrArg (onDiagrams m).map₂ e).trans e'.symm)

/-- A diagram goes to its image. -/
theorem map₂_diagram {a b : UdotSl ℤ m} {F G : a ⟶ b} {γ : SlCell m}
    (h : ∀ p q, γ ∈ uCells (FormalSums.as (C := Shifted (SlDiagrams ℤ m)) a.as).as.as
        (F.X.X p).1.1 (G.X.X q).1.1 ∧
      γ ∈ PreCell.homogeneousPart ℤ uDegree ((F.X.X p).2 - (G.X.X q).2)) :
    (onUdot m).map₂ (UdotSl.diagram γ F G) =
      UdotSl.diagram (uReverse γ) ((onUdot m).map F) ((onUdot m).map G) := by
  refine Idempotents.Karoubi.Hom.ext ?_
  change (onSums m).map₂ (F.p ≫ SlDiagrams.matrix γ F.X G.X ≫ G.p) = _
  rw [(onSums m).map₂_comp, (onSums m).map₂_comp, map₂_matrix h]
  rfl

/-- The unit diagram goes to the unit diagram. -/
theorem map₂_diagram_one {a b : UdotSl ℤ m} {F G : a ⟶ b}
    (h : ∀ p q, (F.X.X p).1.1 = (G.X.X q).1.1 ∧ (F.X.X p).2 = (G.X.X q).2) :
    (onUdot m).map₂ (UdotSl.diagram 1 F G) =
      UdotSl.diagram 1 ((onUdot m).map F) ((onUdot m).map G) := by
  rw [map₂_diagram fun p q => ⟨one_mem_cells_of_eq _ (h p q).1,
    (sub_eq_zero.2 (h p q).2).symm ▸ one_mem_homogeneousPart⟩, map_one]

/-- The source of a generator from the other end. -/
theorem dom_reverse (g : SlGen m) :
    (uReverseGen g).dom KacMoody.leftDom = (g.dom KacMoody.leftDom).map letter := by
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ <;> rfl

/-- The target of a generator from the other end. -/
theorem cod_reverse (g : SlGen m) :
    (uReverseGen g).cod KacMoody.leftCod = (g.cod KacMoody.leftCod).map letter := by
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ <;> rfl

/-- A generator between the words that it has from the other end. -/
theorem uReverse_gen (g : SlGen m) :
    uReverse (FreeAlgebra.ι ℤ ([], g, [])) =
      (uSign g : ℤ) • FreeAlgebra.ι ℤ ([], uReverseGen g, []) :=
  uReverse_ι ([], g, [])

/-- A generating diagram goes to one, up to sign. -/
theorem map₂_generator (g : SlGen m) {mu : Fin (m - 1) → ℤ}
    (hd : wordAct (KacMoody.act (slRoot m)) (g.dom KacMoody.leftDom) (g.reg KacMoody.leftReg) = mu)
    (hc : wordAct (KacMoody.act (slRoot m)) (g.cod KacMoody.leftCod) (g.reg KacMoody.leftReg) = mu)
    {s t : ℤ} (hst : s - t = uDegree g) :
    (onUdot m).map₂ (UdotSl.diagram (FreeAlgebra.ι ℤ ([], g, [])) (UdotSl.word _ _ mu hd s)
        (UdotSl.word _ _ mu hc t)) =
      UdotSl.diagram ((uSign g : ℤ) • FreeAlgebra.ι ℤ ([], uReverseGen g, []))
        ((onUdot m).map (UdotSl.word _ _ mu hd s)) ((onUdot m).map (UdotSl.word _ _ mu hc t)) := by
  rw [← uReverse_gen]
  refine map₂_diagram fun _ _ => ⟨gen_mem_cells g (hd.trans hc.symm), ?_⟩
  exact mem_homogeneousPart_of_eq (ι_mem_homogeneousPart _) hst.symm

/-- The symmetry is additive. -/
theorem onUdot_map₂_add {a b : UdotSl ℤ m} {f g : a ⟶ b} (η θ : f ⟶ g) :
    (onUdot m).map₂ (η + θ) = (onUdot m).map₂ η + (onUdot m).map₂ θ :=
  Idempotents.Karoubi.Hom.ext <| funext fun i => funext fun j =>
    Subtype.ext (onDiagrams_map₂_add (η.f i j).1 (θ.f i j).1)

end FurtherTheory.NodeReversal
