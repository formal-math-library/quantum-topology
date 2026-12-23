/-
Deformations of diagrams in boxes are loose moves.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Box.StraightFamily
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Box.Glue
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Moves

/-!
# Deformations of diagrams in boxes

Smooth families of diagrams with straight ends in boxes glue with the data outside the boxes to
a smooth family of loose data: the pieces and the bases that meet are the same at all times, and
the chains of pieces depend smoothly on the time. Hence deformable diagrams in boxes give
isotopic graphs, with all stages in every set that contains the data outside and the boxes.

## Main results

* `LatticeConjectures.Skein.exists_looseFamily_boxes`: the glued family.
* `LatticeConjectures.Skein.isLooseIsotopic_boxes`: deformable diagrams in boxes give isotopic
  graphs.
-/

open CategoryTheory MonoidalCategory Set Filter Function RibbonGraphB RibbonGraphB.Chain
open RibbonGraphB.Exists RibbonSkein RibbonSkein.EmbeddedRibbonGraph
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {ι : Type}
  [Finite ι] {σ : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {A B : ι → Boundary C} {S : Shape C}

omit [Finite ι] in
/-- Straight families of diagrams in boxes have one matching of their pieces at all times. -/
private theorem matching_eq_of_families (hσ : IsBoxes σ) (hS : IsOuter σ A B S)
    (Fam : ∀ j, Diagram.Family (A j) (B j) univ)
    (hstr : ∀ j t, ((Fam j).diagram t (mem_univ t)).IsStraight) (t : ℝ) :
    (⟨S, fun j => (Fam j).diagram t (mem_univ t), hσ, hS, fun j => hstr j t⟩ :
        Filling σ A B).matching =
      (⟨S, fun j => (Fam j).diagram 0 (mem_univ 0), hσ, hS, fun j => hstr j 0⟩ :
        Filling σ A B).matching := by
  let Fl : ℝ → Filling σ A B := fun t =>
    ⟨S, fun j => (Fam j).diagram t (mem_univ t), hσ, hS, fun j => hstr j t⟩
  set F₀ := Fl 0
  have hpos : ∀ z : F₀.Piece × Bool, F₀.IsOpenBase z → (Fl t).pos z = F₀.pos z := by
    rintro ⟨r | ⟨j, r⟩, e⟩ hz
    · rfl
    · exact congrArg (σ j)
        ((Fam j).strand_free_eq isPreconnected_univ (b := (r, e)) hz (mem_univ t) (mem_univ 0))
  have hann : ∀ p : F₀.Piece, (Fl t).annular p = F₀.annular p := fun p => by
    rcases p with r | p <;> rfl
  have hopen : ∀ z : F₀.Piece × Bool, (Fl t).IsOpenBase z ↔ F₀.IsOpenBase z := by
    rintro ⟨r | p, e⟩ <;> exact Iff.rfl
  refine Matching.eq_of_mate_eq (funext fun z => ?_)
  change (Fl t).mate z = F₀.mate z
  cases ha : F₀.annular z.1
  · by_cases hz : F₀.IsOpenBase z
    · obtain ⟨z', hz'⟩ := F₀.exists_partner hz
      rw [F₀.mate_of_isPartner hz', (Fl t).mate_of_isPartner (z' := z')
        ⟨hz'.1, (hopen z).2 hz'.2.1, (hopen z').2 hz'.2.2.1, by
          rw [hpos z' hz'.2.2.1, hpos z hz'.2.1]; exact hz'.2.2.2⟩]
    · rw [F₀.mate_of_not ha hz]
      exact (Fl t).mate_of_not ((hann z.1).trans ha) fun h => hz ((hopen z).1 h)
  · rw [F₀.mate_of_annular ha]
    exact (Fl t).mate_of_annular ((hann z.1).trans ha)

/-- The data of the chains depend on an assembly through its combinatorial data alone. -/
private theorem shape_congr {P K : Type} [Finite P] [Finite K]
    {T T' : Assembly (Boundary.empty : Boundary C) Boundary.empty P K} (hM : T.M = T'.M)
    (hdir : T.dir = T'.dir) (hcol : T.col = T'.col) (hlegs : T.legs = T'.legs)
    (harrow : T.arrow = T'.arrow) (γ φ : P → ℝ → ℝ × ℝ × ℝ) (κ : K → ℝ × ℝ → ℝ × ℝ × ℝ) :
    Shape.mk T.graph T.diagram.colouring (fun r => T.M.merged γ (T.chain r))
        (fun r => T.M.merged φ (T.chain r)) (fun c => κ ((Finite.equivFin K).symm c)) =
      Shape.mk T'.graph T'.diagram.colouring (fun r => T'.M.merged γ (T'.chain r))
        (fun r => T'.M.merged φ (T'.chain r)) fun c => κ ((Finite.equivFin K).symm c) := by
  cases T
  cases T'
  dsimp only at hM hdir hcol hlegs harrow
  subst hM hdir hcol hlegs harrow
  rfl

/-- **The glued family.** Straight families of diagrams in boxes glue with the outer data to a
family of loose data whose figures are the unions of the figures. -/
theorem exists_looseFamily_boxes (hσ : IsBoxes σ) (hS : IsOuter σ A B S)
    (Fam : ∀ j, Diagram.Family (A j) (B j) univ)
    (hstr : ∀ j t, ((Fam j).diagram t (mem_univ t)).IsStraight) :
    ∃ Φ : LooseFamily C, ∀ t, shapeFigure (Φ.shapeAt t) =
      shapeFigure S ⊔ ⨆ j, ((Fam j).diagram t (mem_univ t)).figure.map (σ j) := by
  let Fl : ℝ → Filling σ A B := fun t =>
    ⟨S, fun j => (Fam j).diagram t (mem_univ t), hσ, hS, fun j => hstr j t⟩
  set F₀ := Fl 0
  have hmate : ∀ t, (Fl t).matching = F₀.matching := fun t =>
    matching_eq_of_families hσ hS Fam hstr t
  have hdir : ∀ t, (Fl t).dir = F₀.dir := fun t => funext fun p => by
    rcases p with r | p <;> rfl
  have hcol : ∀ t, (Fl t).col = F₀.col := fun t => funext fun p => by
    rcases p with r | p <;> rfl
  have hlegs : ∀ t, (Fl t).legs = F₀.legs := fun t => funext fun c => funext fun top => by
    rcases c with c | c <;> rfl
  have harrow : ∀ t, (Fl t).arrow = F₀.arrow := fun t => funext fun c => by
    rcases c with c | c <;> rfl
  choose Θ hΘ hinj hdet hup hcube using fun t => (Fl t).exists_straighteningMap
  let T : ∀ t, Assembly (Boundary.empty : Boundary C) Boundary.empty (Fl t).Piece (Fl t).Coupon :=
    fun t => (Fl t).assembly (hΘ t) (hinj t) (hdet t) (hup t) (hcube t)
  have hT : ∀ t, (Fl t).mergedShape (T t) = Shape.mk (T 0).graph (T 0).diagram.colouring
      (fun r => F₀.matching.merged (Fl t).curve ((T 0).chain r))
      (fun r => F₀.matching.merged (Fl t).frame ((T 0).chain r))
      fun c => (Fl t).plaque ((Finite.equivFin F₀.Coupon).symm c) := fun t =>
    shape_congr (hmate t) (hdir t) (hcol t) (hlegs t) (harrow t) _ _ _
  have hfitsC : ∀ t, F₀.matching.Fits ((Fl t).curve) := fun t => by
    have h : (Fl t).matching.Fits (Fl t).curve := fun x hx =>
      ((Fl t).fits x hx).mono fun _ h => h.1
    rw [hmate t] at h
    exact h
  have hfitsF : ∀ t, F₀.matching.Fits ((Fl t).frame) := fun t => by
    have h : (Fl t).matching.Fits (Fl t).frame := fun x hx =>
      ((Fl t).fits x hx).mono fun _ h => h.2
    rw [hmate t] at h
    exact h
  have hfs : ∀ j r, ContDiff ℝ ∞ ((Fam j).strand r) := fun j r =>
    contDiffOn_univ.1 (by simpa using (Fam j).strand_contDiffOn r)
  have hff : ∀ j r, ContDiff ℝ ∞ ((Fam j).framing r) := fun j r =>
    contDiffOn_univ.1 (by simpa using (Fam j).framing_contDiffOn r)
  have hfp : ∀ j c, ContDiff ℝ ∞ ((Fam j).plaque c) := fun j c =>
    contDiffOn_univ.1 (by simpa using (Fam j).plaque_contDiffOn c)
  have hcurve : ∀ p : F₀.Piece, ContDiff ℝ ∞ fun z : ℝ × ℝ => (Fl z.1).curve p z.2 := by
    rintro (r | ⟨j, r⟩)
    · exact (hS.strand_contDiff r).comp contDiff_snd
    · exact (hσ.contDiff j).comp (hfs j r)
  have hframe : ∀ p : F₀.Piece, ContDiff ℝ ∞ fun z : ℝ × ℝ => (Fl z.1).frame p z.2 := by
    rintro (r | ⟨j, r⟩)
    · exact (hS.framing_contDiff r).comp contDiff_snd
    · exact (((hσ.contDiff j).fderiv_right (m := ∞) (by simp)).comp (hfs j r)).clm_apply (hff j r)
  let Φ : LooseFamily C :=
    { graph := (T 0).graph
      colouring := (T 0).diagram.colouring
      strand := fun r z => F₀.matching.merged ((Fl z.1).curve) ((T 0).chain r) z.2
      framing := fun r z => F₀.matching.merged ((Fl z.1).frame) ((T 0).chain r) z.2
      plaque := fun c z => (Fl z.1).plaque ((Finite.equivFin F₀.Coupon).symm c) z.2
      strand_contDiff := fun r =>
        contDiff_merged_family (M := F₀.matching) (γ := fun t => (Fl t).curve)
          hfitsC hcurve ((T 0).chain r)
      framing_contDiff := fun r =>
        contDiff_merged_family (M := F₀.matching) (γ := fun t => (Fl t).frame)
          hfitsF hframe ((T 0).chain r)
      plaque_contDiff := fun c => by
        rcases (Finite.equivFin F₀.Coupon).symm c with c | ⟨j, c⟩
        · exact (hS.plaque_contDiff c).comp contDiff_snd
        · exact (hσ.contDiff j).comp (hfp j c)
      isLoose := fun t _ => (congrArg Shape.IsLoose (hT t)).mp
        ((Fl t).isLoose_mergedShape (hΘ t) (hinj t) (hdet t) (hup t) (hcube t)).1 }
  exact ⟨Φ, fun t => (congrArg shapeFigure (hT t)).symm.trans
    (((Fl t).isLoose_mergedShape (hΘ t) (hinj t) (hdet t) (hup t) (hcube t)).2.trans
      (Fl t).figure_eq)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {ψ : ℝ × ℝ × ℝ → M} {N : Set (ℝ × ℝ × ℝ)}
  {U : Set M}

/-- **Families in boxes give loose moves.** The graphs with the first and with the last diagrams
of smooth families in the boxes are joined by a loose move. -/
theorem isLooseMove_boxes (hψ : IsSpaceChart o ψ N) (hσ : IsBoxes σ)
    (hσN : ∀ j, range (σ j) ⊆ N) (hS : IsOuter σ A B S) (hN : shapePoints S ⊆ N)
    (hSU : ψ '' shapePoints S ⊆ U) (hσU : ∀ j, (ψ ∘ σ j) '' Icc 0 1 ⊆ U)
    (F : ∀ j, Diagram.Family (A j) (B j) (Icc (0 : ℝ) 1)) {T T' : InManifold C o}
    (hT : T.figure = Figure.image I ψ (shapeFigure S ⊔
      ⨆ j, ((F j).diagram 0 (left_mem_Icc.2 zero_le_one)).figure.map (σ j)))
    (hT' : T'.figure = Figure.image I ψ (shapeFigure S ⊔
      ⨆ j, ((F j).diagram 1 (right_mem_Icc.2 zero_le_one)).figure.map (σ j))) :
    IsLooseMove U T T' := by
  choose F' hstr hfig using fun j => exists_straightFamily (F j)
  obtain ⟨Φ, hΦ⟩ := exists_looseFamily_boxes hσ hS F' fun j t => hstr j t (mem_univ t)
  have hK : ∀ t, shapePoints (Φ.shapeAt t) ⊆ N ∩ ψ ⁻¹' U := fun t =>
    shapePoints_subset_of_figure_eq (hΦ t)
      (subset_inter hN (image_subset_iff.1 hSU)) fun j => subset_inter
        ((image_subset_range _ _).trans (hσN j))
        (image_subset_iff.1 (by rw [← image_comp]; exact hσU j))
  refine ⟨ψ, N, Φ, hψ,
    fun t _ => ⟨fun x hx => (hK t hx).1, image_subset_iff.2 fun x hx => (hK t hx).2⟩, ?_, ?_⟩
  · rw [hT, hΦ]
    congr 3
    funext j
    rw [hfig j _ (mem_univ _)]
    congr 2
    refine Diagram.shape_injective ?_
    change (F j).shapeAt 0 = (F j).shapeAt (Real.smoothTransition 0)
    rw [Real.smoothTransition.zero]
  · rw [hT', hΦ]
    congr 3
    funext j
    rw [hfig j _ (mem_univ _)]
    congr 2
    refine Diagram.shape_injective ?_
    change (F j).shapeAt 1 = (F j).shapeAt (Real.smoothTransition 1)
    rw [Real.smoothTransition.one]

/-- **Deformable diagrams in boxes give isotopic graphs**, inside every set that contains the
outer data and the boxes. -/
theorem isLooseIsotopic_boxes (hψ : IsSpaceChart o ψ N) (hσ : IsBoxes σ)
    (hσN : ∀ j, range (σ j) ⊆ N) (hS : IsOuter σ A B S) (hN : shapePoints S ⊆ N)
    (hSU : ψ '' shapePoints S ⊆ U) (hσU : ∀ j, (ψ ∘ σ j) '' Icc 0 1 ⊆ U)
    {Λ Λ' : ∀ j, Diagram (A j) (B j)} (h : ∀ j, (Λ j).IsDeformableTo (Λ' j))
    {T T' : InManifold C o}
    (hT : T.figure = Figure.image I ψ (shapeFigure S ⊔ ⨆ j, (Λ j).figure.map (σ j)))
    (hT' : T'.figure = Figure.image I ψ (shapeFigure S ⊔ ⨆ j, (Λ' j).figure.map (σ j))) :
    IsLooseIsotopic U T T' := by
  classical
  have := Fintype.ofFinite ι
  have hex : ∀ P : ∀ j, Diagram (A j) (B j), ∃ R : InManifold C o,
      R.figure = Figure.image I ψ (shapeFigure S ⊔ ⨆ j, (P j).figure.map (σ j)) := fun P => by
    obtain ⟨S', h1, h2⟩ := exists_isLoose_boxes hσ hS P
    obtain ⟨R, hR⟩ := exists_looseGraph hψ h1
      (shapePoints_subset_of_figure_eq h2 hN fun j => (image_subset_range _ _).trans (hσN j))
    exact ⟨R, h2 ▸ hR⟩
  choose R hR using hex
  obtain rfl : T = R Λ := InManifold.ext_figure (hT.trans (hR Λ).symm)
  obtain rfl : T' = R Λ' := InManifold.ext_figure (hT'.trans (hR Λ').symm)
  have hone : ∀ (P : ∀ j, Diagram (A j) (B j)) (j : ι) {a a' : Diagram (A j) (B j)},
      a.IsDeformableTo a' →
        IsLooseIsotopic U (R (Function.update P j a)) (R (Function.update P j a')) := by
    intro P j a a' ha
    induction ha with
    | rel a a' h =>
      rcases h with h | h
      · rw [show R (Function.update P j a) = R (Function.update P j a') from
          InManifold.ext_figure (by
            rw [hR, hR]
            congr 3
            funext i
            rcases eq_or_ne i j with rfl | hi
            · simp [h]
            · simp [hi])]
        exact .refl _
      · obtain ⟨F, h₀, h₁⟩ := Diagram.isDeformationStep_iff_exists_family.1 h
        choose K hK using fun i => exists_family_const (P i)
        refine .rel _ _ (isLooseMove_boxes hψ hσ hσN hS hN hSU hσU
          (Function.update K j F) ?_ ?_) <;>
        · rw [hR]
          congr 3
          funext i
          rcases eq_or_ne i j with rfl | hi
          · simp only [Function.update_self]
            first
              | rw [F.eq_diagram (left_mem_Icc.2 zero_le_one) h₀]
              | rw [F.eq_diagram (right_mem_Icc.2 zero_le_one) h₁]
          · simp only [Function.update_of_ne hi, hK]
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  have hmix : ∀ s : Finset ι, IsLooseIsotopic U (R Λ) (R (s.piecewise Λ' Λ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.piecewise_empty]; exact .refl _
    | insert a s has ih =>
      refine .trans _ _ _ ih ?_
      have h1 := hone (s.piecewise Λ' Λ) a (h a)
      rw [← Finset.piecewise_insert] at h1
      rwa [show Function.update (s.piecewise Λ' Λ) a (Λ a) = s.piecewise Λ' Λ by
        rw [← Finset.piecewise_eq_of_notMem s Λ' Λ has, Function.update_eq_self]] at h1
  simpa using hmix Finset.univ

end LatticeConjectures.Skein
