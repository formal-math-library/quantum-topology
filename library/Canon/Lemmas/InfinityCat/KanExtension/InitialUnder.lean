import Canon.Lemmas.InfinityCat.CartesianEdgeOp
import Canon.Lemmas.InfinityCat.KanExtension.OutsideExtension
import Canon.Lemmas.InfinityCat.KanExtension.TerminalExtension

/-!
# Right Kan extensions along initial arrows

Let `Y` be a class of objects of a category such that under every object outside `Y` there is an
initial arrow to `Y`, and let `q` be an inner fibration with Cartesian lifts over the images of
these arrows.  Then the maps over the base that send these arrows to Cartesian edges restrict by
a trivial fibration to the maps on the chains in `Y` (Lurie, *Higher topos theory*, Proposition
4.3.2.15).

## Main definitions and results

* `InfinityCat.KanExtension.legSections`: the maps that send the initial arrows to Cartesian
  edges.
* `InfinityCat.KanExtension.exists_extension_of_initial_under`: they extend from the chains
  in `Y`, in families.
-/

universe v u

open CategoryTheory Simplicial SSet Opposite Limits MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat.KanExtension

variable {Q : Type (max u v)} [Category.{v} Q] {Y : Qᵒᵖ → Prop} {X S : SSet.{max u v}} (q : X ⟶ S)
  (t : ∀ b, ¬ Y b → Below Y b)

/-- The arrow out of an outside object to the chosen object of `Y`. -/
abbrev leg (b : Qᵒᵖ) (hb : ¬ Y b) : (nerve Q) _⦋1⦌ :=
  ComposableArrows.mk₁ (t b hb).hom.unop

/-- The maps that send the chosen arrows to Cartesian edges over `q`. -/
def legSections : Set (nerve Q ⟶ X) :=
  {G | ∀ b hb, IsCoCartesianEdge (opFunctor.map q) (opObjEquiv.symm (G.app _ (leg t b hb)))}

/-- The leg of a cone of outside objects, read backwards. -/
theorem app_outsideCone_edge (G : nerve Q ⟶ X) (b : Qᵒᵖ) (x : Below Y b) :
    (nerveMap (outsideCone Y b) ≫ dual (𝟭 Qᵒᵖ) G).app _
        (nerve.edgeMk (Join.edge x (0 : Fin 1))).edge =
      opObjEquiv.symm (G.app (op ⦋1⦌) (ComposableArrows.mk₁ x.hom.unop)) := by
  refine congrArg opObjEquiv.symm (congrArg (G.app (op ⦋1⦌)) ?_)
  refine ComposableArrows.ext₁ rfl rfl ?_
  change ((x.hom : x.left.obj ⟶ b) ≫ 𝟙 b).unop = 𝟙 _ ≫ x.hom.unop ≫ 𝟙 _
  simp

variable {q} {v : nerve Q ⟶ S}

/-- **Restriction from the sections with Cartesian initial arrows lifts against monomorphisms.** -/
theorem exists_extension_of_initial_under [InnerFibration q]
    (ht : ∀ b hb, IsTerminal (t b hb))
    (hlift : ∀ b hb (y : X _⦋0⦌), q.app _ y = v.app _ ((nerve Q).δ 0 (leg t b hb)) →
      ∃ e : X _⦋1⦌, X.δ 0 e = y ∧ q.app _ e = v.app _ (leg t b hb) ∧
        IsCoCartesianEdge (opFunctor.map q) (opObjEquiv.symm e))
    {K₀ K : SSet.{max u v}} (i₀ : K₀ ⟶ K) [Mono i₀]
    (g : (chainsIn Y : SSet.{max u v}) ⊗ K ⟶ X) (hg : g ≫ q = fst _ _ ≫ (chainsIn Y).ι ≫ v)
    (G₀ : nerve Q ⊗ K₀ ⟶ X) (hG₀ : (chainsIn Y).ι ▷ K₀ ≫ G₀ = (chainsIn Y : SSet.{max u v}) ◁ i₀ ≫ g)
    (hG₀q : G₀ ≫ q = fst _ _ ≫ v)
    (hG₀g : ∀ a : K₀ _⦋0⦌, lift (𝟙 _) (const a) ≫ G₀ ∈ legSections q t) :
    ∃ G : nerve Q ⊗ K ⟶ X, (chainsIn Y).ι ▷ K ≫ G = g ∧ G ≫ q = fst _ _ ≫ v ∧
      (∀ a : K _⦋0⦌, lift (𝟙 _) (const a) ≫ G ∈ legSections q t) ∧ nerve Q ◁ i₀ ≫ G = G₀ := by
  have := SSet.JoyalHorn.innerFibration_op (F := q)
  refine exists_family_extension_of_mono Set.univ (fun G hG _ b hb ↦ ?_) (fun g hg _ ↦ ?_)
    i₀ g hg (fun _ ↦ trivial) G₀ hG₀ hG₀q hG₀g
  · refine NerveCone.isColimitOver_of_isTerminal (ht b hb) ?_
    rw [app_outsideCone_edge]
    exact hG b hb
  · have hcone : ∀ b hb, ∃ F : nerve (Join (Below Y b) (Fin 1)) ⟶ X.op,
        nerveMap (Join.inclLeft (Below Y b) (Fin 1)) ≫ F = belowGiven b g ∧
        F ≫ opFunctor.map q = nerveMap (outsideCone Y b) ≫ dual (𝟭 Qᵒᵖ) v ∧
        NerveCone.IsColimitOver (opFunctor.map q) F ∧
        IsCoCartesianEdge (opFunctor.map q)
          (F.app _ (nerve.edgeMk (Join.edge (t b hb) (0 : Fin 1))).edge) := by
      intro b hb
      let y : X _⦋0⦌ :=
        opObjEquiv ((belowGiven b g).app (op ⦋0⦌) (nerveEquiv.symm (t b hb)))
      have hy : q.app _ y = v.app _ ((nerve Q).δ 0 (leg t b hb)) := by
        refine (congrArg (fun φ ↦ opObjEquiv (φ.app (op ⦋0⦌) (nerveEquiv.symm (t b hb))))
          (belowGiven_comp b hg)).trans ?_
        exact congrArg (v.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
      obtain ⟨e, he₀, he, hco⟩ := hlift b hb y hy
      obtain ⟨F, hFD, hFw, hF, hFe⟩ := NerveCone.exists_isColimitOver_of_isTerminal (ht b hb)
        (belowGiven b g) (nerveMap (outsideCone Y b) ≫ dual (𝟭 Qᵒᵖ) v) (belowGiven_comp b hg)
        (opObjEquiv.symm e) (by
          rw [op_δ]
          exact (congrArg opObjEquiv.symm he₀).trans (Equiv.symm_apply_apply _ _)) (by
          rw [app_outsideCone_edge]
          exact congrArg opObjEquiv.symm he) hco
      exact ⟨F, hFD, hFw, hF, hFe.symm ▸ hco⟩
    choose F hFD hFw hF hFe using hcone
    obtain ⟨G, hGg, hGv, hGF⟩ := exists_chainsIn_extension g v hg F hFw hF hFD
    refine ⟨G, hGg, hGv, fun b hb ↦ ?_⟩
    rw [← app_outsideCone_edge G b (t b hb), hGF b hb]
    exact hFe b hb

end InfinityCat.KanExtension
