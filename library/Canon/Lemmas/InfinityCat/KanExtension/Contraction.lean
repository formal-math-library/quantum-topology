import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.InitialExtension
import Canon.Lemmas.InfinityCat.KanExtension.ColimitCriterion
import Canon.Lemmas.InfinityCat.KanExtension.TerminalExtension

/-!
# Colimit cones on contracted categories

Let a category `K` be contracted to a category with a terminal object: there are functors
`r : K ⥤ K₀` and `i : K₀ ⥤ K`, a transformation from `r ⋙ i` to the identity, and `r` sends an
object `k₀` to a terminal one.  A cone on `K` that sends the transformation and its arrow from
`k₀` to coCartesian edges is a colimit cone, and a diagram that sends the transformation to
coCartesian edges has such a cone over every cone in the base (compare Lurie, *Higher topos
theory*, Example 4.3.1.4 and Proposition 4.1.1.8).

## Main results

* `InfinityCat.NerveCone.isColimitOver_of_contraction`: the criterion.
* `InfinityCat.NerveCone.exists_isColimitOver_of_contraction`: existence.
-/

universe v u

open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat.NerveCone

variable {K K₀ : Type u} [Category.{v} K] [Category.{v} K₀] {n : ℕ}

/-- A functor acts on cones with `r + 1` vertices. -/
abbrev onCones (i : K₀ ⥤ K) (r : ℕ) : Join K₀ (Fin (r + 1)) ⥤ Join K (Fin (r + 1)) :=
  Join.mapPair i (𝟭 _)

/-- A functor keeps the chains that miss a vertex. -/
theorem nerveMap_onCones_mem_rim (i : K₀ ⥤ K) (r : ℕ) {d : SimplexCategoryᵒᵖ}
    {x : (nerve (Join K₀ (Fin (r + 1)))).obj d} (hx : x ∈ (rim K₀ r).obj d) :
    (nerveMap (onCones i r)).app d x ∈ (rim K r).obj d := by
  obtain ⟨l, hl⟩ := hx
  refine ⟨l, fun j hj ↦ hl j ?_⟩
  change (onCones i r).obj ((x : ComposableArrows (Join K₀ (Fin (r + 1))) _).obj j) = _ at hj
  rcases hxj : (x : ComposableArrows (Join K₀ (Fin (r + 1))) _).obj j with a | a
  · rw [hxj] at hj
    cases hj
  · rw [hxj] at hj
    exact congrArg Join.right (Join.right.inj hj)

variable {i : K₀ ⥤ K} {r : K ⥤ K₀}

/-- A transformation to the identity acts on cones, constantly at the vertices. -/
def contraction (ε : r ⋙ i ⟶ 𝟭 K) (n : ℕ) : onCones r n ⋙ onCones i n ⟶ 𝟭 _ :=
  Join.mkNatTrans
    { app := fun k ↦ (Join.inclLeft K _).map (ε.app k)
      naturality := fun k k' f ↦ by
        refine ((Join.inclLeft K (Fin (n + 1))).map_comp _ _).symm.trans (Eq.trans ?_
          ((Join.inclLeft K (Fin (n + 1))).map_comp _ _))
        exact congrArg (Join.inclLeft K (Fin (n + 1))).map (ε.naturality f) }
    { app := fun j ↦ 𝟙 _
      naturality := fun j j' f ↦ (Category.comp_id _).trans (Category.id_comp _).symm }
    (by ext ⟨k, j⟩; exact Subsingleton.elim (α := PUnit) _ _)

variable {X S : SSet.{max u v}} {p : X ⟶ S} {F : nerve (Join K (Fin 1)) ⟶ X}

theorem transformation_mem_rim (ε : r ⋙ i ⟶ 𝟭 K) (n : ℕ) {d : SimplexCategoryᵒᵖ}
    (x : (nerve (Join K (Fin (n + 1)))).obj d) (hx : x ∈ (rim K n).obj d)
    (t : (Δ[1] : SSet.{max u v}).obj d) :
    (nerveHomotopy (contraction ε n)).app d (x, t) ∈ (rim K n).obj d := by
  obtain ⟨l, hl⟩ := hx
  refine ⟨l, fun j hj ↦ hl j ?_⟩
  change ((ComposableArrows.mk₁ (contraction ε n)).obj
    ((SimplexCategory.toCat.map (stdSimplex.objEquiv t)).toFunctor.obj j)).obj
      ((x : ComposableArrows (Join K (Fin (n + 1))) _).obj j) = _ at hj
  generalize (SimplexCategory.toCat.map (stdSimplex.objEquiv t)).toFunctor.obj j = s at hj
  rcases hxj : (x : ComposableArrows (Join K (Fin (n + 1))) _).obj j with a | a <;>
    rw [hxj] at hj
  · revert s
    refine Fin.forall_fin_two.2 ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> cases h
  · revert s
    exact Fin.forall_fin_two.2 ⟨fun h ↦ congrArg Join.right (Join.right.inj h), fun h ↦ h⟩

/-- The cone at the vertex `0` commutes with the action on cones. -/
theorem inclZero_comp_onCones (i : K₀ ⥤ K) (n : ℕ) :
    inclZero K₀ n ⋙ onCones i n = onCones i 0 ⋙ inclZero K n := by
  refine CategoryTheory.Functor.hext (fun a ↦ ?_) fun a b g ↦ ?_
  · rcases a with a | a <;> rfl
  · cases g <;> rfl

/-- **A contraction to a category with a terminal object gives colimit cones.**  If `r` and `i`
contract `K` to a category in which `r t` is terminal, and a cone sends the transformation to the
identity and its arrow from `t` to coCartesian edges, it is a colimit cone. -/
theorem isColimitOver_of_contraction [InnerFibration p] [Quasicategory S] (ε : r ⋙ i ⟶ 𝟭 K)
    {k₀ : K} (ht : IsTerminal (r.obj k₀))
    (hε : ∀ k, IsCoCartesianEdge p
      (F.app _ (ComposableArrows.mk₁ ((Join.inclLeft K (Fin 1)).map (ε.app k)))))
    (h : IsCoCartesianEdge p (F.app _ (nerve.edgeMk (Join.edge k₀ (0 : Fin 1))).edge)) :
    IsColimitOver p F := by
  have h' : IsCoCartesianEdge p
      (F.app _ (nerve.edgeMk (Join.edge (i.obj (r.obj k₀)) (0 : Fin 1))).edge) := by
    let g : (Join.left (i.obj (r.obj k₀)) : Join K (Fin 1)) ⟶ Join.left k₀ :=
      (Join.inclLeft K (Fin 1)).map (ε.app k₀)
    let c : (nerve (Join K (Fin 1))) _⦋2⦌ := ComposableArrows.mk₂ g (Join.edge k₀ 0)
    refine (congrArg (IsCoCartesianEdge p) ((congrArg (F.app _)
      (nerve.δ₁_mk₂_eq g (Join.edge k₀ 0))).symm.trans (δ_naturality_apply F 1 c))).mpr
      (IsCoCartesianEdge.long_of_triangle inferInstance (F.app _ c) ?_ ?_)
    · exact (congrArg (IsCoCartesianEdge p) ((δ_naturality_apply F 2 c).symm.trans
        (congrArg (F.app _) (nerve.δ₂_mk₂_eq g (Join.edge k₀ 0))))).mpr (hε k₀)
    · exact (congrArg (IsCoCartesianEdge p) ((δ_naturality_apply F 0 c).symm.trans
        (congrArg (F.app _) (nerve.δ₀_mk₂_eq g (Join.edge k₀ 0))))).mpr h
  intro n f w hfw hf
  let R := rim K (n + 1)
  let f₀ : (rim K₀ (n + 1) : SSet.{max u v}) ⟶ X :=
    Subcomplex.lift ((rim K₀ (n + 1)).ι ≫ nerveMap (onCones i (n + 1))) (by
      rintro d _ ⟨x, rfl⟩
      exact nerveMap_onCones_mem_rim i (n + 1) x.2) ≫ f
  obtain ⟨G₀, hG₀, hG₀w⟩ := isColimitOver_of_isTerminal (p := p)
    (F := nerveMap (onCones i 0) ≫ F) ht (by
      refine (congrArg (fun z ↦ IsCoCartesianEdge p (F.app _ z)) ?_).mpr h'
      exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim (α := PUnit) _ _))
    n f₀ (nerveMap (onCones i (n + 1)) ≫ w)
    (by
      ext d x
      exact congrArg (fun ψ : (R : SSet.{max u v}) ⟶ S ↦ ψ.app d ⟨_, _⟩) hfw)
    (by
      rw [← hf]
      ext d x
      exact congrArg (f.app d) (Subtype.ext (congrArg (fun Θ ↦ (nerveMap Θ).app d x)
        (inclZero_comp_onCones i (n + 1)))))
  let α := contraction ε (n + 1)
  let H : (R : SSet.{max u v}) ⊗ Δ[1] ⟶ R :=
    Subcomplex.lift (R.ι ▷ Δ[1] ≫ nerveHomotopy α) (by
      rintro d _ ⟨x, rfl⟩
      exact transformation_mem_rim ε (n + 1) x.1.1 x.1.2 x.2)
  obtain ⟨G, hG, hG₀', hGw, -⟩ := exists_coCartesian_homotopy_extension (p := p) R (H ≫ f)
    (nerveMap (onCones r (n + 1)) ≫ G₀) (nerveHomotopy α ≫ w)
    (by
      ext d x
      refine Eq.trans ?_ (congrArg (fun ψ ↦ ψ.app d
        ⟨(nerveMap (onCones r (n + 1))).app d x.1, nerveMap_onCones_mem_rim r (n + 1) x.2⟩)
          hG₀).symm
      refine congrArg (f.app d) (Subtype.ext ?_)
      exact congrArg (fun ψ : nerve (Join K (Fin (n + 2))) ⟶ _ ↦ ψ.app d x.1) (ι₀_nerveHomotopy α))
    (by
      rw [Category.assoc, hfw]
      rfl)
    (by
      rw [Category.assoc, hG₀w, ← Category.assoc, ← Category.assoc, ι₀_nerveHomotopy]
      rfl)
    (fun k ↦ by
      obtain ⟨z, hz⟩ := nerveEquiv.symm.surjective k.1
      have hk : (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H)).1 =
          ComposableArrows.mk₁ (α.app z) := by
        rw [← component_nerveHomotopy, hz]
        rfl
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      rcases z with a | j
      · refine (congrArg (IsCoCartesianEdge p) ?_).mpr (hε a)
        rw [← hf]
        refine congrArg (f.app _) (Subtype.ext (hk.trans ?_))
        exact ComposableArrows.ext₁ rfl rfl
          ((Category.comp_id _).symm.trans (Category.id_comp _).symm)
      · refine (congrArg (IsCoCartesianEdge p) ?_).mpr (isCoCartesianEdge_of_invStruct p
          (e := X.σ 0 (f.app _ k)) ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩)
        rw [← σ_naturality_apply]
        refine congrArg (f.app _) (Subtype.ext (hk.trans ?_))
        exact (nerve.σ₀_mk₀_eq (Join.right j)).symm.trans
          (congrArg ((nerve (Join K (Fin (n + 2)))).σ 0) hz))
    fun b hb ↦ absurd (vertex_mem_rim b) hb
  refine ⟨ι₁ ≫ G, ?_, ?_⟩
  · have e : ι₁ ≫ R.ι ▷ Δ[1] ≫ G = R.ι ≫ ι₁ ≫ G := rfl
    rw [← e, hG]
    ext d x
    refine congrArg (f.app d) (Subtype.ext ?_)
    exact congrArg (fun ψ : nerve (Join K (Fin (n + 2))) ⟶ _ ↦ ψ.app d x.1) (ι₁_nerveHomotopy α)
  · rw [Category.assoc, hGw, ← Category.assoc, ι₁_nerveHomotopy]
    rfl

/-- The contraction of the cone restricts to that of the category. -/
theorem whiskerRight_inclLeft_contraction (ε : r ⋙ i ⟶ 𝟭 K) (n : ℕ) :
    nerveMap (Join.inclLeft K (Fin (n + 1))) ▷ Δ[1] ≫ nerveHomotopy (contraction ε n) =
      nerveHomotopy ε ≫ nerveMap (Join.inclLeft K (Fin (n + 1))) :=
  (whiskerRight_nerveMap_comp_nerveHomotopy _ _).trans
    (nerveHomotopy_comp_nerveMap_eq_whiskerRight ε (Join.inclLeft K (Fin (n + 1)))).symm

instance : Mono (nerveMap (Join.inclLeft K (Fin (n + 1)))) :=
  have := fun d ↦ (mono_iff_injective ((nerveMap (Join.inclLeft K (Fin (n + 1)))).app d)).2
    fun _ _ h ↦ comp_inclLeft_injective h
  NatTrans.mono_of_mono_app _

/-- **Existence of colimit cones on contracted categories.**  A diagram that sends the
transformation to coCartesian edges extends to a colimit cone over every cone in the base, with
a coCartesian arrow from every object that `r` sends to a terminal one. -/
theorem exists_isColimitOver_of_contraction [Quasicategory S] (hp : IsCoCartesianFibration p)
    (ε : r ⋙ i ⟶ 𝟭 K) {k₀ : K} (ht : IsTerminal (r.obj k₀)) (D : nerve K ⟶ X)
    (w : nerve (Join K (Fin 1)) ⟶ S) (hD : D ≫ p = nerveMap (Join.inclLeft K (Fin 1)) ≫ w)
    (hε : ∀ k, IsCoCartesianEdge p (D.app _ (ComposableArrows.mk₁ (ε.app k)))) :
    ∃ F : nerve (Join K (Fin 1)) ⟶ X, nerveMap (Join.inclLeft K (Fin 1)) ≫ F = D ∧ F ≫ p = w ∧
      IsColimitOver p F ∧
        IsCoCartesianEdge p (F.app _ (nerve.edgeMk (Join.edge k₀ (0 : Fin 1))).edge) := by
  have := hp.1
  let L := nerveMap (Join.inclLeft K (Fin 1))
  let α := contraction ε 0
  obtain ⟨e, he₁, he, hco⟩ := hp.2 (D.app (op ⦋0⦌) (nerveEquiv.symm (i.obj (r.obj k₀))))
    (w.app _ (nerve.edgeMk (Join.edge (i.obj (r.obj k₀)) (0 : Fin 1))).edge) (by
      rw [← δ_naturality_apply, (nerve.edgeMk (Join.edge (i.obj (r.obj k₀)) (0 : Fin 1))).src_eq]
      exact congrArg (fun φ : nerve K ⟶ S ↦ φ.app (op ⦋0⦌) (nerveEquiv.symm (i.obj (r.obj k₀))))
        hD.symm)
  obtain ⟨F₀, hF₀D, hF₀w, -, hF₀e⟩ := exists_isColimitOver_of_isTerminal (p := p) ht
    (nerveMap i ≫ D) (nerveMap (onCones i 0) ≫ w)
    (by rw [Category.assoc, hD]; rfl) e
    (he₁.trans (congrArg (D.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)))
    (he.trans (congrArg (w.app _)
      (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim (α := PUnit) _ _)))) hco
  let A := Subcomplex.range L
  let s : (A : SSet.{max u v}) ⟶ nerve K := inv (Subcomplex.toRange L)
  have hs : s ≫ L = A.ι := by
    rw [IsIso.inv_comp_eq]
    rfl
  have hA : ∀ b : (nerve (Join K (Fin 1))) _⦋0⦌, b ∉ A.obj (op ⦋0⦌) →
      b = nerveEquiv.symm (Join.right 0) := fun b hb ↦ by
    rcases hz : b.obj 0 with a | j
    · exact absurd ⟨nerveEquiv.symm a, ComposableArrows.ext₀ hz.symm⟩ hb
    · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact ComposableArrows.ext₀ hz
  obtain ⟨G, hG, hG₀, hGw, hGc⟩ := exists_coCartesian_homotopy_extension (p := p) A
    (s ▷ Δ[1] ≫ nerveHomotopy ε ≫ D) (nerveMap (onCones r 0) ≫ F₀) (nerveHomotopy α ≫ w)
    (by
      have e₁ : ι₀ ≫ s ▷ Δ[1] = s ≫ ι₀ := rfl
      rw [← Category.assoc, e₁, Category.assoc, ← Category.assoc ι₀, ι₀_nerveHomotopy, ← hs,
        Category.assoc]
      refine congrArg (s ≫ ·) ((congrArg (nerveMap r ≫ ·) hF₀D.symm).trans ?_)
      rfl)
    (by
      rw [Category.assoc, Category.assoc, hD, ← Category.assoc (nerveHomotopy ε),
        ← whiskerRight_inclLeft_contraction, ← hs, comp_whiskerRight]
      simp only [Category.assoc]
      rfl)
    (by
      rw [Category.assoc, hF₀w, ← Category.assoc, ← Category.assoc, ι₀_nerveHomotopy]
      rfl)
    (fun k ↦ by
      rw [lift_whiskerRight_assoc, const_comp]
      obtain ⟨a, ha⟩ := nerveEquiv.symm.surjective (s.app _ k)
      rw [← ha, ← Category.assoc, SSet.yonedaEquiv_comp, component_nerveHomotopy]
      exact hε a)
    (fun b hb ↦ by
      obtain rfl := hA b hb
      refine ⟨X.σ 0 ((nerveMap (onCones r 0) ≫ F₀).app _ (nerveEquiv.symm (Join.right 0))),
        δ_comp_σ_succ_apply 0 _, ?_, isCoCartesianEdge_of_invStruct p
          ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩⟩
      rw [← Category.assoc, SSet.yonedaEquiv_comp, component_nerveHomotopy, σ_naturality_apply]
      refine Eq.trans (congrArg (S.σ 0) ?_) ((σ_naturality_apply w 0 _).symm.trans
        (congrArg (w.app _) (nerve.σ₀_mk₀_eq (Join.right (0 : Fin 1)))))
      exact (congrArg (fun ψ : nerve (Join K₀ (Fin 1)) ⟶ S ↦ ψ.app (op ⦋0⦌)
        ((nerveMap (onCones r 0)).app _ (nerveEquiv.symm (Join.right 0)))) hF₀w).trans
          (congrArg (w.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)))
  have hFD : L ≫ ι₁ ≫ G = D := by
    have e₁ : L ≫ ι₁ ≫ G = ι₁ ≫ Subcomplex.toRange L ▷ Δ[1] ≫ A.ι ▷ Δ[1] ≫ G := rfl
    rw [e₁, hG, ← comp_whiskerRight_assoc, IsIso.hom_inv_id, MonoidalCategory.id_whiskerRight,
      Category.id_comp, ← Category.assoc, ι₁_nerveHomotopy]
    rfl
  have hleg : IsCoCartesianEdge p
      ((ι₁ ≫ G).app _ (nerve.edgeMk (Join.edge k₀ (0 : Fin 1))).edge) := by
    refine isCoCartesianEdge_app_end hp.1 G _ ?_ hGc
    rw [hG₀]
    refine (congrArg (IsCoCartesianEdge p) (Eq.trans ?_ hF₀e)).mpr hco
    exact congrArg (F₀.app _) (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim (α := PUnit) _ _))
  refine ⟨ι₁ ≫ G, hFD, ?_, isColimitOver_of_contraction ε ht (fun k ↦ ?_) hleg, hleg⟩
  · rw [Category.assoc, hGw, ← Category.assoc, ι₁_nerveHomotopy]
    rfl
  · refine (congrArg (IsCoCartesianEdge p) ?_).mpr (hε k)
    rw [← hFD]
    exact congrArg ((ι₁ ≫ G).app _) (ComposableArrows.ext₁ rfl rfl
      ((Category.comp_id _).symm.trans (Category.id_comp _).symm))

end InfinityCat.NerveCone
