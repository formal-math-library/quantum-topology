import Canon.Lemmas.InfinityCat.CoCartesianOfComposite
import Canon.Lemmas.InfinityCat.LeftFibrationComposite
import Canon.Lemmas.InfinityCat.PullbackCoproductClasses

/-!
# Images of classes of edges with given ends

The image of a class of edges under a map of simplicial sets, as a class between given vertices.

## Main definitions and results

* `InfinityCat.classOver`: the image of a class.
* `InfinityCat.existsUnique_classOver`: coproducts from fibre products of left fibrations.
* `InfinityCat.exists_edge_over_of_classOver`: in an inner fibration an edge moves over every edge
  of the class of its image.
* `InfinityCat.exists_edge_of_classOver_comp`: edges between the ends of two edges out of a vertex
  of a left fibration.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet

namespace InfinityCat

variable {X B A : SSet.{u}} {x x' x'' : X _⦋0⦌} {b b' b'' : B _⦋0⦌} {a a' : A _⦋0⦌}

/-- The image of a class, between given vertices. -/
def classOver (f : X ⟶ B) (h : f.app _ x = b) (h' : f.app _ x' = b') (m : hoObj x ⟶ hoObj x') :
    hoObj b ⟶ hoObj b' :=
  eqToHom (congrArg hoObj h.symm) ≫ imageClass f m ≫ eqToHom (congrArg hoObj h')

theorem classOver_comp (f : X ⟶ B) (h : f.app _ x = b) (h' : f.app _ x' = b')
    (h'' : f.app _ x'' = b'') (m : hoObj x ⟶ hoObj x') (m' : hoObj x' ⟶ hoObj x'') :
    classOver f h h'' (m ≫ m') = classOver f h h' m ≫ classOver f h' h'' m' := by
  subst h h' h''
  simp [classOver, imageClass_comp]

theorem classOver_edgeClass (f : X ⟶ B) (h : f.app _ x = b) (h' : f.app _ x' = b') (e : Edge x x')
    (e' : Edge b b') (he : f.app _ e.edge = e'.edge) :
    classOver f h h' (edgeClass e) = edgeClass e' := by
  subst h h'
  obtain rfl : e.map f = e' := Edge.ext he
  exact (Category.id_comp _).trans (Category.comp_id _)

theorem classOver_classOver [Quasicategory X] (f : X ⟶ B) (g : B ⟶ A) (h : f.app _ x = b)
    (h' : f.app _ x' = b') (hg : g.app _ b = a) (hg' : g.app _ b' = a')
    (m : hoObj x ⟶ hoObj x') : classOver g hg hg' (classOver f h h' m) =
      classOver (f ≫ g) ((congrArg _ h).trans hg) ((congrArg _ h').trans hg') m := by
  subst h h' hg hg'
  have key {y y' : B _⦋0⦌} (m : hoObj y ⟶ hoObj y') : 𝟙 _ ≫ m ≫ 𝟙 _ = m :=
    (Category.id_comp _).trans (Category.comp_id _)
  have key' {y y' : A _⦋0⦌} (m : hoObj y ⟶ hoObj y') : 𝟙 _ ≫ m ≫ 𝟙 _ = m :=
    (Category.id_comp _).trans (Category.comp_id _)
  exact (key' _).trans ((congrArg (imageClass g) (key _)).trans
    ((imageClass_imageClass f g m).trans (key' _).symm))

theorem classOver_congr {f g : X ⟶ B} (hfg : f = g) (h : f.app _ x = b) (h' : f.app _ x' = b')
    (hg : g.app _ x = b) (hg' : g.app _ x' = b') (m : hoObj x ⟶ hoObj x') :
    classOver f h h' m = classOver g hg hg' m := by
  subst hfg
  rfl

/-- **The coproduct of two corepresenting vertices**, with given ends. -/
theorem existsUnique_classOver [Quasicategory B] {X₁ X₂ : SSet.{u}} [Quasicategory X₁]
    [Quasicategory X₂] {r₁ : X₁ ⟶ B} {r₂ : X₂ ⟶ B} (hr₁ : leftFibrations r₁)
    (hr₂ : leftFibrations r₂) {ι₁ : X₁ _⦋0⦌} {ι₂ : X₂ _⦋0⦌} (h₁ : IsStronglyInitial ι₁)
    (h₂ : IsStronglyInitial ι₂) {w : (pullback r₁ r₂ : SSet.{u}) _⦋0⦌} (hw : IsStronglyInitial w)
    (k₁ : hoObj ι₁ ⟶ hoObj ((pullback.fst r₁ r₂).app _ w))
    (k₂ : hoObj ι₂ ⟶ hoObj ((pullback.snd r₁ r₂).app _ w)) {b₁ b₂ v : B _⦋0⦌}
    (e₁ : r₁.app _ ι₁ = b₁) (e₂ : r₂.app _ ι₂ = b₂)
    (hv : r₁.app _ ((pullback.fst r₁ r₂).app _ w) = v)
    (hv' : r₂.app _ ((pullback.snd r₁ r₂).app _ w) = v) (z : B _⦋0⦌) (p₁ : hoObj b₁ ⟶ hoObj z)
    (p₂ : hoObj b₂ ⟶ hoObj z) : ∃! t : hoObj v ⟶ hoObj z,
      classOver r₁ e₁ hv k₁ ≫ t = p₁ ∧ classOver r₂ e₂ hv' k₂ ≫ t = p₂ := by
  subst e₁ e₂ hv
  simpa [classOver] using existsUnique_of_isStronglyInitial_pullback hr₁ hr₂ h₁ h₂ hw k₁ k₂ z p₁ p₂

/-- In an inner fibration composable edges have a composite over a given one. -/
theorem exists_edge_comp_over {X B : SSet.{u}} (q : X ⟶ B) [InnerFibration q] {x y z : X _⦋0⦌}
    {a b c : B _⦋0⦌} (f : Edge x y) (g : Edge y z) {e : Edge a b} {e' : Edge b c} {e'' : Edge a c}
    (σ : Edge.CompStruct e e' e'') (hf : q.app _ f.edge = e.edge) (hg : q.app _ g.edge = e'.edge) :
    ∃ h : Edge x z, q.app _ h.edge = e''.edge := by
  let v : Fin 3 → X _⦋1⦌ := ![g.edge, g.edge, f.edge]
  have hv (i j : Fin 2) (hij : i ≤ j) (hi : i.castSucc ≠ 1) (hj : j.succ ≠ 1) :
      X.δ i (v j.succ) = X.δ j (v i.castSucc) := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hj
    · exact f.tgt_eq.trans g.src_eq.symm
    · exact absurd rfl hi
    · exact absurd rfl hi
  obtain ⟨s, hs, hsσ⟩ := exists_simplex_of_innerFibration q (m := 0) 1 (by simp)
    (by simp [Fin.lt_def]) v hv σ.simplex fun j hj => by
      fin_cases j
      · exact σ.d₀.trans hg.symm
      · exact absurd rfl hj
      · exact σ.d₂.trans hf.symm
  refine ⟨Edge.mk (X.δ 1 s) ?_ ?_, ?_⟩
  · have h : X.δ 1 (X.δ 2 s) = x := (congrArg _ (hs 2 (by decide))).trans f.src_eq
    exact (δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl s).symm.trans h
  · have h : X.δ 0 (X.δ 0 s) = z := (congrArg _ (hs 0 (by decide))).trans g.tgt_eq
    exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl s).trans h
  · change q.app _ (X.δ 1 s) = _
    rw [δ_naturality_apply, hsσ, σ.d₁]

/-- In an inner fibration an edge may be moved over another edge of the class of its image. -/
theorem exists_edge_over_of_classOver [Quasicategory B] (f : X ⟶ B) [InnerFibration f]
    (h : f.app _ x = b) (h' : f.app _ x' = b') (e : Edge x x') {e' : Edge b b'}
    (he : classOver f h h' (edgeClass e) = edgeClass e') :
    ∃ e₁ : Edge x x', f.app _ e₁.edge = e'.edge := by
  subst h h'
  rw [classOver_edgeClass f rfl rfl e (e.map f) rfl] at he
  obtain ⟨σ⟩ := (TwoCells.nonempty_compStruct_iff (e.map f) (Edge.id _) e').2
    ((congrArg (_ ≫ ·) (SSet.Truncated.HomotopyCategory.homMk_id _)).trans
      ((Category.comp_id _).trans he))
  exact exists_edge_comp_over f e (Edge.id x') σ rfl (congrArg Edge.edge (Edge.map_id x' f))

/-- Two edges out of a vertex of a left fibration are joined by an edge over a given one if the
classes of their images are. -/
theorem exists_edge_of_classOver_comp [Quasicategory B] {q : X ⟶ B} (hq : leftFibrations q)
    (h : q.app _ x = b) (h' : q.app _ x' = b') (h'' : q.app _ x'' = b'') (e : Edge x x')
    (e'' : Edge x x'') {m : Edge b' b''}
    (w : classOver q h h' (edgeClass e) ≫ edgeClass m = classOver q h h'' (edgeClass e'')) :
    ∃ e' : Edge x' x'', q.app _ e'.edge = m.edge := by
  subst h h' h''
  rw [classOver_edgeClass q rfl rfl e (e.map q) rfl,
    classOver_edgeClass q rfl rfl e'' (e''.map q) rfl] at w
  obtain ⟨σ⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2 w
  obtain ⟨e', he', -⟩ := hq.exists_comparison e e'' σ
  exact ⟨e', he'⟩

end InfinityCat
