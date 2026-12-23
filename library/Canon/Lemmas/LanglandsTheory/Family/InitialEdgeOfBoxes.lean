import Canon.Lemmas.LanglandsTheory.Family.BoxFilling

/-!
# Edges of a family whose crossings are initial are initial

An edge of the family on correspondences is initial when, at each of its outputs, the crossing is
strongly initial: prism sections extend to the parts of level zero, then over the parts of one
output at a time, which meet only there and at the ends, and then to all parts with the output at
the second level along their moves to level one.

## Main results

* `LanglandsTheory.isInitialEdge_of_isBoxInitial`
-/

universe w

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  InfinityCat InfinityCat.MarkedPair LanglandsSpectral

noncomputable section

namespace LanglandsTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {σ : ComposableArrows O 1} {p : E ⟶ B ⊗ NFin.{w}}

/-- A part with the output at the second level is one of the parts of an output. -/
theorem exists_mem_sourceOf_or_outputOf {x : SubOperation π σ} (hx : x.last = 1) :
    ∃ c, (x.first = 0 → x ∈ sourceOf c) ∧ (x.level = 1 → x ∈ outputOf c) := by
  obtain ⟨f, l, la, hf, hl, r⟩ := x
  obtain rfl : la = 1 := hx
  refine ⟨r, ?_, ?_⟩
  · rintro (rfl : f = 0)
    obtain rfl | rfl := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) l
    exacts [Or.inl rfl, Or.inr rfl]
  · rintro (rfl : l = 1)
    obtain rfl | rfl := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) f
    exacts [Or.inl rfl, Or.inr rfl]

/-- Connected parts with the output at the second level are parts of one output. -/
theorem eq_of_hom {x y : SubOperation π σ} (f : x ⟶ y) {c c' : Fin (π.obj (σ.obj 1)).card}
    (hx : x ∈ sourceOf c ∪ outputOf c) (hy : y ∈ sourceOf c' ∪ outputOf c') : c = c' := by
  rcases hx with (rfl | rfl) | (rfl | rfl) <;> rcases hy with (rfl | rfl) | (rfl | rfl) <;>
    exact (Option.some.inj ((positionMap_map_self le_rfl _).symm.trans f.map_root)).symm

/-- The points over the parts of different outputs do not meet. -/
theorem eq_of_mem_boxParts {c c' : Fin (π.obj (σ.obj 1)).card} {d : SimplexCategoryᵒᵖ}
    {x : (partPoints ω σ ⊗ (Δ[1] : SSet.{w})).obj d} (h : x ∈ (boxParts ω c).obj d)
    (h' : x ∈ (boxParts ω c').obj d) : c = c' :=
  eq_of_hom (𝟙 (partAt ω σ x.1 0)) (h.imp (fun h => h 0) fun h => h 0)
    (h'.imp (fun h => h 0) fun h => h 0)

/-- Points over connected parts from the first level are over the parts of one output. -/
theorem exists_mem_boxParts_of_sources {d : SimplexCategoryᵒᵖ}
    {x : (partPoints ω σ ⊗ (Δ[1] : SSet.{w})).obj d}
    (h : x ∈ (prismOver ω σ (sourceParts σ)).obj d) : ∃ c, x ∈ (boxParts ω c).obj d := by
  have hx : ∀ i, ∃ c, partAt ω σ x.1 i ∈ sourceOf c := fun i =>
    (exists_mem_sourceOf_or_outputOf (h i).2).imp fun _ hc => hc.1 (h i).1
  choose c hc using hx
  refine ⟨c 0, Or.inl fun i => ?_⟩
  rw [eq_of_hom (((pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app d x.1).map
    (homOfLE (Fin.zero_le i))) (Or.inl (hc 0)) (Or.inl (hc i))]
  exact hc i

/-- Points over connected parts at level one are over the parts of one output. -/
theorem exists_mem_boxParts_of_levelOne {d : SimplexCategoryᵒᵖ}
    {x : (partPoints ω σ ⊗ (Δ[1] : SSet.{w})).obj d}
    (h : x ∈ (prismOver ω σ (levelOneParts σ)).obj d) : ∃ c, x ∈ (boxParts ω c).obj d := by
  have hx : ∀ i, ∃ c, partAt ω σ x.1 i ∈ outputOf c := fun i =>
    (exists_mem_sourceOf_or_outputOf (le_antisymm (Fin.le_last _)
      ((h i).ge.trans (partAt ω σ x.1 i).le_last))).imp fun _ hc => hc.2 (h i)
  choose c hc using hx
  refine ⟨c 0, Or.inr fun i => ?_⟩
  rw [eq_of_hom (((pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app d x.1).map
    (homOfLE (Fin.zero_le i))) (Or.inr (hc 0)) (Or.inr (hc i))]
  exact hc i

/-- The data for the moves to level one are given by the parts of the single outputs. -/
theorem relevelBase_eq_sup :
    relevelBase ω σ = (prismEnds ω σ ⊔ lowPrism ω σ) ⊔ Finset.univ.sup (boxParts ω (σ := σ)) := by
  refine le_antisymm (sup_le (sup_le le_sup_left ?_) ?_)
    (sup_le (le_sup_left.trans le_sup_left) (Finset.sup_le fun c _ => ?_))
  · intro d x hx
    obtain ⟨c, hc⟩ := exists_mem_boxParts_of_sources hx
    exact Or.inr (Finset.le_sup (f := boxParts ω (σ := σ)) (Finset.mem_univ c) d hc)
  · intro d x hx
    obtain ⟨c, hc⟩ := exists_mem_boxParts_of_levelOne hx
    exact Or.inr (Finset.le_sup (f := boxParts ω (σ := σ)) (Finset.mem_univ c) d hc)
  · refine sup_le ?_ ?_
    · intro d x hx
      exact Or.inl (Or.inr fun i => (hx i).elim (fun e => e ▸ ⟨rfl, rfl⟩) fun e => e ▸ ⟨rfl, rfl⟩)
    · intro d x hx
      exact Or.inr fun i => (hx i).elim (fun e => e ▸ rfl) fun e => e ▸ rfl

/-- All points are over parts of level zero or over parts with the output at the second level. -/
theorem top_le_lowPrism_sup_crossParts :
    (⊤ : (partPoints ω σ ⊗ (Δ[1] : SSet.{w})).Subcomplex) ≤
      lowPrism ω σ ⊔ prismOver ω σ (crossParts σ) := by
  intro d x _
  let F := (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app d x.1
  obtain h | h := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) (partAt ω σ x.1 (Fin.last _)).last
  · refine Or.inl fun i => ?_
    exact (F.map (homOfLE (Fin.le_last i))).level_le.trans
      ((partAt ω σ x.1 (Fin.last _)).le_last.trans h.le)
  · exact Or.inr fun i => le_antisymm (Fin.le_last _)
      (h.ge.trans (F.map (homOfLE (Fin.le_last i))).last_le)

variable [Quasicategory B] (hW : leftFibrations (lift ω β)) (hp : IsCoCartesianFibration p)
  (hpart : HasPartitionExtensions p)

include hW hp hpart

/-- Prism sections extend over the parts of all outputs. -/
theorem extendsFixing_relevelBase {s : partPoints ω σ ⟶ E}
    (hs : IsCorrespondenceSection ω β p σ s) (h : ∀ c, IsBoxInitial β p s c) :
    ExtendsFixing p (fst _ _ ≫ partPoints.base ω β σ) (prismEdges ω σ)
      ((prismBase ω σ).ι ≫ fst _ _ ≫ s) (prismEnds ω σ) (relevelBase ω σ) := by
  have hlow := extendsFixing_lowPrism hW hp hpart hs
  suffices hboxes : ∀ S : Finset (Fin (π.obj (σ.obj 1)).card),
      ExtendsFixing p (fst _ _ ≫ partPoints.base ω β σ) (prismEdges ω σ)
        ((prismBase ω σ).ι ≫ fst _ _ ≫ s) (prismEnds ω σ)
        ((prismEnds ω σ ⊔ lowPrism ω σ) ⊔ S.sup (boxParts ω (σ := σ))) by
    rw [relevelBase_eq_sup]
    exact hboxes _
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using hlow
  | insert c S hc ih =>
    rw [Finset.sup_insert, sup_comm (boxParts ω (σ := σ) c), ← sup_assoc]
    refine ih.trans (extendsFixing_sup_inf (ih.base.trans ih.le) ?_)
    have hdisj : ∀ (d : SimplexCategoryᵒᵖ) x, x ∈ (S.sup (boxParts ω (σ := σ))).obj d →
        x ∉ (boxParts ω c).obj d := by
      refine Finset.sup_induction
        (p := fun A : (partPoints ω σ ⊗ (Δ[1] : SSet.{w})).Subcomplex =>
          ∀ (d : SimplexCategoryᵒᵖ) x, x ∈ A.obj d → x ∉ (boxParts ω c).obj d)
        (fun _ _ h _ => h) ?_ ?_
      · rintro A hA A' hA' d x (hx | hx)
        exacts [hA d x hx, hA' d x hx]
      · exact fun c' hc' d x hx hx' => hc (eq_of_mem_boxParts hx hx' ▸ hc')
    have heq : ((prismEnds ω σ ⊔ lowPrism ω σ) ⊔ S.sup (boxParts ω (σ := σ))) ⊓ boxParts ω c =
        (prismEnds ω σ ⊔ lowPrism ω σ) ⊓ boxParts ω c :=
      le_antisymm (fun d x hx => ⟨hx.1.resolve_right fun h => hdisj d x h hx.2, hx.2⟩)
        fun d x hx => ⟨Or.inl hx.1, hx.2⟩
    rw [heq]
    exact extendsFixing_box hp.1 (h c)

/-- **An edge with initial crossings at all outputs is initial.** -/
theorem isInitialEdge_of_isBoxInitial (e : (correspondenceFamily ω β p) _⦋1⦌)
    (h : ∀ c, IsBoxInitial β p e.2.1 c) : IsInitialEdge ω β p e := by
  have hall := (extendsFixing_relevelBase hW hp hpart e.2.2 h).trans
    (extendsFixing_relevel hW hp e.2.1)
  have htop : relevelBase ω e.1 ⊔ prismOver ω e.1 (crossParts e.1) = ⊤ :=
    top_unique (top_le_lowPrism_sup_crossParts.trans
      (sup_le_sup_right ((le_sup_right.trans le_sup_left).trans le_sup_left) _))
  exact (congrArg (ExtendsFixing p _ _ _ _) htop).mp hall

end LanglandsTheory

end
