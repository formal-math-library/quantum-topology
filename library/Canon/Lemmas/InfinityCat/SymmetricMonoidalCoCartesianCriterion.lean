import Canon.Lemmas.InfinityCat.CoCartesianAlongRho
import Canon.Lemmas.InfinityCat.CoCartesianComposition
import Canon.Lemmas.InfinityCat.GammaDiagonalTransformation
import Canon.Lemmas.InfinityCat.SectionKan.InertMaps

/-!
# CoCartesian pushforwards reduce to inert and fold maps

In a symmetric monoidal infinity-category an edge is coCartesian when its composites with the
coCartesian edges over the `ρ^i` are.  A pointed map is inert followed by a fold, after composing
with a `ρ^i`, and a fold of `n + 1` points factors through the fold of two.  So a map out of a
covariant mapping simplex sends all pushes to coCartesian edges as soon as it does so over inert
maps and over the folds of none and of two points (Lurie, *Higher algebra*, Remark 2.1.2.19).

## Main results

* `InfinityCat.FinPtd.eq_top_of_folds`: the classes of pointed maps with these closure properties.
* `InfinityCat.firstVertexSimplex.isCoCartesianEdge_of_folds`,
  `InfinityCat.gammaDiagonal.sendsPushesToCoCartesian_of_folds`: the criterion.
-/

universe w v u

open CategoryTheory Simplicial Opposite SSet Limits

namespace InfinityCat

/-- A class of pointed maps that is closed under composition, is detected by the composites with
the `ρ^i`, and contains the inert maps and the folds of none and of two points, is everything. -/
theorem FinPtd.eq_top_of_folds {W : MorphismProperty FinPtd.{w}} [W.IsStableUnderComposition]
    (hinert : FinPtd.inertMaps ≤ W) (hzero : W (FinPtd.fold 0)) (htwo : W (FinPtd.fold 2))
    (hrho : ∀ {a b : FinPtd.{w}} (f : a ⟶ b), (∀ i, W (f ≫ FinPtd.rho b.card i)) → W f) :
    W = ⊤ := by
  have hfold : ∀ n, W (FinPtd.fold.{w} n) := by
    intro n
    induction n with
    | zero => exact hzero
    | succ n ih =>
      let g : FinPtd.of.{w} (n + 1) ⟶ FinPtd.of 2 :=
        fun j => some (if (j : ℕ) < n then (0 : Fin 2) else 1)
      let r : FinPtd.of.{w} (n + 1) ⟶ FinPtd.of n :=
        fun j => if h : (j : ℕ) < n then some ⟨j, h⟩ else none
      have hr : FinPtd.inertMaps r := fun p => by
        refine ⟨⟨p, Nat.lt_succ_of_lt p.2⟩, dif_pos p.2, fun j hj => Fin.ext ?_⟩
        dsimp only [r] at hj
        split_ifs at hj with hjn
        have e : (⟨(j : ℕ), hjn⟩ : Fin n) = p := Option.some.inj hj
        exact (congrArg Fin.val e :)
      have hg : W g := hrho g fun i => by
        fin_cases i
        · have e : g ≫ FinPtd.rho.{w} 2 0 = r ≫ FinPtd.fold.{w} n :=
            funext fun (j : Fin (n + 1)) => by
            change Option.bind _ _ = Option.bind _ _
            by_cases h : (j : ℕ) < n <;>
              simp only [g, r, h, if_true, if_false, dite_true, dite_false, Option.bind_some,
                Option.bind_none] <;> rfl
          exact e ▸ W.comp_mem _ _ (hinert _ hr) ih
        · have e : g ≫ FinPtd.rho.{w} 2 1 = FinPtd.rho.{w} (n + 1) (Fin.last n) :=
            funext fun (j : Fin (n+1)) => by
              change Option.bind _ _ = _
              by_cases h : (j : ℕ) < n <;>
                simp only [g, h, if_true, if_false, Option.bind_some]
              · exact (if_neg (show j ≠ Fin.last n from Fin.ne_of_lt h)).symm
              · exact (if_pos (Fin.ext (show (j : ℕ) = n by omega))).symm
          exact e ▸ hinert _ (FinPtd.inertMaps_rho _ _)
      have e : g ≫ FinPtd.fold.{w} 2 = FinPtd.fold.{w} (n + 1) := rfl
      exact e ▸ W.comp_mem _ _ hg htwo
  refine eq_top_iff.2 fun a b f _ => hrho f fun i => ?_
  let h : a ⟶ FinPtd.of.{w} 1 := f ≫ FinPtd.rho b.card i
  have e : FinPtd.toSupport h ≫ FinPtd.fold.{w} (Fintype.card (FinPtd.Support h)) = h :=
    funext fun j => by
      rw [FinPtd.comp_apply]
      unfold FinPtd.toSupport
      by_cases hj : h j ≠ none
      · obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hj
        rw [dif_pos hj, hk]
        exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)
      · rw [dif_neg hj, not_ne_iff.1 hj]
        rfl
  change W h
  rw [← e]
  exact W.comp_mem _ _ (hinert _ (FinPtd.inertMaps_toMid h)) (hfold _)

variable {X : SSet.{w}} {q : X ⟶ NFin.{w}}

namespace firstVertexSimplex

variable {C : Type u} [Category.{v} C] (G : C ⥤ SSet.{max u v})

/-- The simplex of a chain and of the degeneracy of a vertex at its first object. -/
def degenerateCell {n : ℕ} (c : ComposableArrows C n) (z : (G.obj (c.obj 0)) _⦋0⦌) :
    (firstVertexSimplex G) _⦋n⦌ :=
  ⟨c, (G.obj (c.obj 0)).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op z⟩

/-- The degeneracy of an edge of a vertex. -/
theorem degenerateCell_eq_σ (c : ComposableArrows C 1) (z : (G.obj (c.obj 0)) _⦋0⦌) :
    degenerateCell G c z = ⟨c, (G.obj (c.obj 0)).σ 0 z⟩ :=
  Sigma.ext rfl (heq_of_eq (congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => (G.obj (c.obj 0)).map θ.op z)
    (Subsingleton.elim _ _)))

/-- A pullback of the simplex of a vertex is that of its pushforward to the new first object. -/
theorem map_degenerateCell {n m : ℕ} (c : ComposableArrows C n) (z : (G.obj (c.obj 0)) _⦋0⦌)
    (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    (firstVertexSimplex G).map θ.op (degenerateCell G c z) =
      degenerateCell G ((nerve C).map θ.op c)
        ((G.map (c.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))))).app _ z) := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  change (G.map (c.map _)).app _ ((G.obj _).map θ.op ((G.obj _).map _ z)) = _
  rw [← Functor.map_comp_apply, ← op_comp,
    Subsingleton.elim (θ ≫ SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0)]
  exact NatTrans.naturality_apply _ _ _

/-- Equal chains and vertices give equal simplices. -/
theorem congr_degenerateCell {n : ℕ} {c c' : ComposableArrows C n} (h : c = c')
    {z : (G.obj (c.obj 0)) _⦋0⦌} {z' : (G.obj (c'.obj 0)) _⦋0⦌} (hz : HEq z z') :
    degenerateCell G c z = degenerateCell G c' z' := by
  subst h
  rw [eq_of_heq hz]

variable {G : FinPtd.{w} ⥤ SSet.{w}} {H : firstVertexSimplex G ⟶ X}

/-- **Pushes are coCartesian if they are over inert maps and folds of none and two points.** -/
theorem isCoCartesianEdge_of_folds (hq : IsSymmetricMonoidal q) (hH : H ≫ q = base G)
    (hinert : ∀ {a b : FinPtd.{w}} (f : a ⟶ b), FinPtd.inertMaps f → ∀ z,
      IsCoCartesianEdge q (H.app _ (degenerateCell G (ComposableArrows.mk₁ f) z)))
    (hzero : ∀ z,
      IsCoCartesianEdge q (H.app _ (degenerateCell G (ComposableArrows.mk₁ (FinPtd.fold 0)) z)))
    (htwo : ∀ z,
      IsCoCartesianEdge q (H.app _ (degenerateCell G (ComposableArrows.mk₁ (FinPtd.fold 2)) z)))
    (c : ComposableArrows FinPtd.{w} 1) (z : (G.obj (c.obj 0)) _⦋0⦌) :
    IsCoCartesianEdge q (H.app _ (degenerateCell G c z)) := by
  let W : MorphismProperty FinPtd.{w} := fun a b f => ∀ z : (G.obj a) _⦋0⦌,
    IsCoCartesianEdge q (H.app _ (degenerateCell G (ComposableArrows.mk₁ f) z))
  let pt (a : FinPtd.{w}) (z : (G.obj a) _⦋0⦌) :=
    degenerateCell G (ComposableArrows.mk₀ a) z
  have hid : ∀ (a : FinPtd.{w}) (z : (G.obj a) _⦋0⦌) (f : a ⟶ a) (_ : f = 𝟙 a),
      (G.map f).app _ z = z := by
    rintro a z _ rfl
    rw [G.map_id]
    rfl
  have hδ₁ : ∀ {a b : FinPtd.{w}} (f : a ⟶ b) z,
      (firstVertexSimplex G).δ 1 (degenerateCell G (ComposableArrows.mk₁ f) z) = pt a z :=
    fun {a b} f z => by
      refine (map_degenerateCell G _ z _).trans ?_
      refine congr_degenerateCell G ?_ ?_
      · exact ComposableArrows.ext₀ rfl
      · exact heq_of_eq (hid a z _ rfl)
  have hδ₀ : ∀ {a b : FinPtd.{w}} (f : a ⟶ b) z,
      (firstVertexSimplex G).δ 0 (degenerateCell G (ComposableArrows.mk₁ f) z) =
        pt b ((G.map f).app _ z) :=
    fun {a b} f z => by
      refine (map_degenerateCell G _ z _).trans ?_
      refine congr_degenerateCell G ?_ ?_
      · exact ComposableArrows.ext₀ rfl
      · exact HEq.rfl
  let edge {a b : FinPtd.{w}} (f : a ⟶ b) (z : (G.obj a) _⦋0⦌) :
      Edge (pt a z) (pt b ((G.map f).app _ z)) :=
    Edge.mk (degenerateCell G (ComposableArrows.mk₁ f) z) (hδ₁ f z) (hδ₀ f z)
  have htri : ∀ {a b c : FinPtd.{w}} (f : a ⟶ b) (g : b ⟶ c) (z : (G.obj a) _⦋0⦌),
      ∃ t, (firstVertexSimplex G).δ 2 t = (edge f z).edge ∧
        (firstVertexSimplex G).δ 0 t = (edge g ((G.map f).app _ z)).edge ∧
        (firstVertexSimplex G).δ 1 t = (edge (f ≫ g) z).edge := by
    intro a b c f g z
    refine ⟨degenerateCell G (ComposableArrows.mk₂ f g) z, ?_, ?_, ?_⟩ <;>
      refine (map_degenerateCell G (ComposableArrows.mk₂ f g) z _).trans ?_ <;>
      refine congr_degenerateCell G ?_ ?_
    · exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    · exact heq_of_eq (hid a z _ rfl)
    · exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    · exact HEq.rfl
    · exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    · exact heq_of_eq (hid a z _ rfl)
  let q' : X ⟶ nerve FinPtd.{w} := q
  have hqi : InnerFibration q' := hq.isCoCartesianFibration.1
  have : W.IsStableUnderComposition := ⟨fun {a b c} f g hf hg z => by
    obtain ⟨t, t₂, t₀, t₁⟩ := htri f g z
    have h := IsCoCartesianEdge.comp_triangle (q := q') hqi (H.app _ t)
      (by rw [← δ_naturality_apply, t₂]; exact hf z)
      (by rw [← δ_naturality_apply, t₀]; exact hg _)
    rw [← δ_naturality_apply, t₁] at h
    exact h⟩
  have hW : W = ⊤ := FinPtd.eq_top_of_folds (fun _ _ f hf => hinert f hf) hzero htwo
    fun {a b} f hf z => by
      obtain ⟨n⟩ := b
      have hb : q.app _ (H.app _ (pt ⟨n⟩ ((G.map f).app _ z))) = NFin.pt n :=
        (ConcreteCategory.congr_hom (NatTrans.congr_app hH _) _).trans
          (ComposableArrows.ext₀ rfl)
      refine hq.isCoCartesianEdge_of_rho ((edge f z).map H) hb fun i => ?_
      obtain ⟨t, t₂, t₀, t₁⟩ := htri f (FinPtd.rho n i) z
      exact ⟨_, (edge (FinPtd.rho n i) ((G.map f).app _ z)).map H,
        (Edge.mk (edge (f ≫ FinPtd.rho n i) z).edge (edge _ z).src_eq
          ((edge _ z).tgt_eq.trans (congrArg (pt _)
            (congrArg (fun φ => φ.app (op ⦋0⦌) z) (G.map_comp f (FinPtd.rho n i)))))).map H,
        hinert _ (FinPtd.inertMaps_rho n i) _,
        (ConcreteCategory.congr_hom (NatTrans.congr_app hH _) _).trans rfl,
        ⟨(Edge.CompStruct.mk t t₂ t₀ t₁).map H⟩, hf i z⟩
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective c
  exact (show W f by rw [hW]; trivial) z

end firstVertexSimplex

namespace gammaDiagonal

variable {F : HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{w} 1} {C : SSet.{w}}
  {q : C ⟶ NFin.{w}} {H : gammaDiagonal F ⟶ C}

/-- **A map over `N(Fin_*)` out of the diagonal sends pushes to coCartesian edges if it does so
over inert maps and over the folds of none and of two points.** -/
theorem sendsPushesToCoCartesian_of_folds (hq : IsSymmetricMonoidal q) (hH : H ≫ q = base F)
    (hinert : ∀ {a b : FinPtd.{w}} (f : a ⟶ b), FinPtd.inertMaps f → ∀ z,
      IsCoCartesianEdge q
        (H.app (op ⦋1⦌) ⟨ComposableArrows.mk₁ f, ((gammaDiagonalDiagram F).obj a).σ 0 z⟩))
    (hzero : ∀ z, IsCoCartesianEdge q (H.app (op ⦋1⦌) ⟨ComposableArrows.mk₁ (FinPtd.fold 0),
      ((gammaDiagonalDiagram F).obj (FinPtd.of 0)).σ 0 z⟩))
    (htwo : ∀ z, IsCoCartesianEdge q (H.app (op ⦋1⦌) ⟨ComposableArrows.mk₁ (FinPtd.fold 2),
      ((gammaDiagonalDiagram F).obj (FinPtd.of 2)).σ 0 z⟩)) :
    SendsPushesToCoCartesian F q H := fun c z => by
  refine Eq.mp ?_ (firstVertexSimplex.isCoCartesianEdge_of_folds (H := H) hq hH
    (fun f hf z => ?_) (fun z => ?_) (fun z => ?_) c z)
  · rw [firstVertexSimplex.degenerateCell_eq_σ]
    rfl
  all_goals rw [firstVertexSimplex.degenerateCell_eq_σ]
  exacts [hinert f hf z, hzero z, htwo z]

end gammaDiagonal

end InfinityCat
