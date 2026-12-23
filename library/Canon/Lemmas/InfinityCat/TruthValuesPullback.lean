import Canon.Lemmas.InfinityCat.TruthValuesMonoidal
import Canon.Lemmas.InfinityCat.BaseChange

/-!
# Families of truth values over a functor to pointed finite sets

The nerve of the category `PropFam` of finite families of propositions, with its map to the
nerve of pointed finite sets, is the symmetric monoidal infinity-category of truth values, with
disjunction as tensor product.  For a functor `Φ : B ⥤ FinPtd` we describe its pullbacks along
the nerve of `Φ`: for a pullback square with corner `C`, with projections `t` to the nerve of
`PropFam` and `r` to the nerve of `B`, the map `r` is a coCartesian fibration whose fibre over
`b` is the nerve of the poset of families of propositions indexed by the points of `Φ b`.  It
is used as a target in examples, for instance for the cut functor from the `n`-fold simplex
category, where it is the infinity-category of truth values with `n` compatible tensor
products, all equal to disjunction.

## Main definitions and results

All of them take the pullback square `sq : IsPullback t r proj (baseMap Φ)` as an argument.

* `pullVertex sq b p`, `pullEdge sq f p p' h`: the vertex and the edge of `C` given by families
  of propositions; `exists_eq_pullVertex`, `exists_eq_pullEdge`: all vertices and edges are of
  this form.
* `isCoCartesianEdge_pullEdge_iff`: an edge is coCartesian exactly when its target is the
  pushforward of its source; `isCoCartesianFibration_snd`.
* `pullMap sq G fam hfam`: the map from the nerve of a category `J` given by a functor
  `G : J ⥤ B` and families of propositions over the values of `G ⋙ Φ`, monotone along the
  morphisms of `J`; `exists_eq_pullMap`: every map from the nerve of `J` lying over the nerve of
  `G` is of this form; `pull_hom_ext`.
* `pullFibreIso sq b`: the fibre over `b` is the nerve of a poset of families;
  `isAssociatedFunctor_snd_iff`: the functor associated to the edge of `f` is the pushforward
  along `Φ f`, and it is the only one.
* `exists_isAssociatedFunctor_snd`: the Segal condition for a family of morphisms that `Φ`
  sends to the maps keeping one point each.
* `isThin_fibre`: a fibre over an object `b₀` with `Φ b₀ = ⟨1⟩` is thin: it is the nerve of
  the poset of truth values, so that its colimits are disjunctions
  (`IsThin.exists_isColimitCocone_iff`).
-/

universe v u w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

section Generic

variable {E B : Type u} [Category.{v} E] [Category.{v} B]

/-- Let `P : E ⥤ B` be a functor.  A 2-simplex of the nerve of `E` whose first edge is `f`,
whose long edge is `g` and whose last edge lies over `w` gives a factorisation of `g` as
`f ≫ h` with `P h = w`. -/
theorem exists_comp_eq_of_two_simplex (P : E ⥤ B) {x y z : E} (f : x ⟶ y) (g : x ⟶ z)
    (w : P.obj y ⟶ P.obj z) (σ : (nerve E) _⦋2⦌)
    (h2 : (nerve E).δ 2 σ = ComposableArrows.mk₁ f)
    (h1 : (nerve E).δ 1 σ = ComposableArrows.mk₁ g)
    (h0 : (nerveMap P).app _ ((nerve E).δ 0 σ) = ComposableArrows.mk₁ w) :
    ∃ h : y ⟶ z, P.map h = w ∧ f ≫ h = g := by
  obtain ⟨a₀, a₁, a₂, u, v, rfl⟩ := ComposableArrows.mk₂_surjective σ
  rw [nerve.δ₂_mk₂_eq] at h2
  rw [nerve.δ₁_mk₂_eq] at h1
  obtain ⟨e0, e1, hu⟩ := (mk₁_eq_mk₁_iff _ _).1 h2
  subst e0 e1
  obtain ⟨_, e2, huv⟩ := (mk₁_eq_mk₁_iff _ _).1 h1
  subst e2
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hu huv
  subst hu
  rw [nerve.δ₀_mk₂_eq, nerveMap_app_mk₁] at h0
  obtain ⟨_, _, hv⟩ := (mk₁_eq_mk₁_iff _ _).1 h0
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hv
  exact ⟨v, hv, huv⟩

end Generic

namespace IsThin

variable {Q Q' K : SSet.{u}} {val : Q _⦋0⦌ → Prop} {adm : Prop → Prop}

/-- A simplicial set isomorphic to a thin simplicial set is thin, for the valuation carried
over along the isomorphism. -/
theorem of_iso (hQ : IsThin Q val adm) (e : Q' ≅ Q) :
    IsThin Q' (fun z => val (e.hom.app _ z)) adm := by
  obtain ⟨hadm, hmono, hext, hlift⟩ := hQ
  refine ⟨fun z => hadm _, fun E => ?_, fun X f g h => ?_, fun X φ hφ hφ' => ?_⟩
  · have := hmono (e.hom.app _ E)
    rw [← δ_naturality_apply, ← δ_naturality_apply] at this
    exact this
  · rw [← cancel_mono e.hom]
    exact hext X _ _ h
  · obtain ⟨f, hf⟩ := hlift X φ hφ hφ'
    refine ⟨f ≫ e.inv, fun v => ?_⟩
    have hfe : (f ≫ e.inv) ≫ e.hom = f := by
      rw [Category.assoc, e.inv_hom_id, Category.comp_id]
    have : e.hom.app _ ((f ≫ e.inv).app _ v) = f.app _ v :=
      congrArg (fun ψ : X ⟶ Q => ψ.app _ v) hfe
    change val (e.hom.app _ ((f ≫ e.inv).app _ v)) ↔ φ v
    rw [this]
    exact hf v

/-- In a thin simplicial set whose vertices take all truth values, a diagram `D` has a colimit
cocone with vertex `x` exactly when the value of `x` is the disjunction of the values of the
vertices of the diagram. -/
theorem exists_isColimitCocone_iff (hQ : IsThin Q val fun _ => True) (D : K ⟶ Q)
    (x : Q _⦋0⦌) :
    (∃ h : K ⊗ Δ[1] ⟶ Q, ι₀ ≫ h = D ∧ IsColimitCocone h x) ↔
      (val x ↔ ∃ k : K _⦋0⦌, val (D.app _ k)) := by
  constructor
  · rintro ⟨h, rfl, hcol⟩
    obtain ⟨hx, hsup⟩ := (hQ.isColimitCocone_iff h x).1 hcol
    refine ⟨hsup, fun ⟨k, hk⟩ => ?_⟩
    have hmono := hQ.2.1 (yonedaEquiv (CartesianMonoidalCategory.lift (const k) (𝟙 Δ[1]) ≫ h))
    rw [δ_one_component h k, δ_zero_component h k, hx, const_app_vertex] at hmono
    exact hmono hk
  · intro hx
    obtain ⟨h, hh⟩ := hQ.2.2.2 (K ⊗ Δ[1])
      (fun v => (stdSimplex.obj₀Equiv v.2 = 0 ∧ val (D.app _ v.1)) ∨
        (stdSimplex.obj₀Equiv v.2 = 1 ∧ val x)) (fun _ => trivial) (by
        intro E
        have hle := stdSimplex_δ_one_le_δ_zero E.2
        have key : ∀ a b : Fin 2, a ≤ b →
            (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 1) := by decide
        rintro (⟨ha, hv⟩ | ⟨ha, hv⟩)
        · rcases key _ _ hle with ⟨-, hb⟩ | ⟨-, hb⟩ | ⟨ha', -⟩
          · refine Or.inl ⟨hb, ?_⟩
            have := hQ.2.1 (D.app _ E.1)
            rw [← δ_naturality_apply, ← δ_naturality_apply] at this
            exact this hv
          · exact Or.inr ⟨hb, hx.2 ⟨_, hv⟩⟩
          · exact absurd (ha.symm.trans ha') (by decide)
        · rcases key _ _ hle with ⟨ha', -⟩ | ⟨ha', -⟩ | ⟨-, hb⟩
          · exact absurd (ha.symm.trans ha') (by decide)
          · exact absurd (ha.symm.trans ha') (by decide)
          · exact Or.inr ⟨hb, hv⟩)
    have h₀ : ι₀ ≫ h = D := by
      refine hQ.2.2.1 _ _ _ fun v => (hh _).trans ?_
      constructor
      · rintro (⟨-, hv⟩ | ⟨h', -⟩)
        · exact hv
        · have h'' : (0 : Fin 2) = 1 :=
            (rfl : stdSimplex.obj₀Equiv (ι₀.app (op ⦋0⦌) v).2 = 0).symm.trans h'
          exact absurd h'' (by decide)
      · exact fun hv => Or.inl ⟨rfl, hv⟩
    have h₁ : ι₁ ≫ h = const x := by
      refine hQ.2.2.1 _ _ _ fun v => (hh _).trans ?_
      rw [const_app_vertex]
      constructor
      · rintro (⟨h', -⟩ | ⟨-, hv⟩)
        · have h'' : (1 : Fin 2) = 0 :=
            (rfl : stdSimplex.obj₀Equiv (ι₁.app (op ⦋0⦌) v).2 = 1).symm.trans h'
          exact absurd h'' (by decide)
        · exact hv
      · exact fun hv => Or.inr ⟨rfl, hv⟩
    refine ⟨h, h₀, (hQ.isColimitCocone_iff h x).2 ⟨h₁, ?_⟩⟩
    rw [h₀]
    exact hx.1

end IsThin

namespace PropFam

variable {B : Type w} [Category.{0} B] (Φ : B ⥤ FinPtd.{w})

/-- The map from the nerve of `B` to the nerve of pointed finite sets induced by `Φ`. -/
def baseMap : nerve B ⟶ NFin.{w} := nerveMap Φ

/-- The map of nerves induced by `Φ` sends the vertex of `b` to the vertex of `Φ b`. -/
theorem baseMap_app_mk₀ (b : B) :
    (baseMap Φ).app (op ⦋0⦌) (ComposableArrows.mk₀ b) = ComposableArrows.mk₀ (Φ.obj b) :=
  nerveMap_app_mk₀ Φ b

/-- The map of nerves induced by `Φ` sends the edge of `f` to the edge of `Φ f`. -/
theorem baseMap_app_mk₁ {b b' : B} (f : b ⟶ b') :
    (baseMap Φ).app (op ⦋1⦌) (ComposableArrows.mk₁ f) = ComposableArrows.mk₁ (Φ.map f) :=
  nerveMap_app_mk₁ Φ f

/-! ### Pullback squares

From here on `C` is the corner of a pullback square `sq` over the map `proj` from the nerve of
`PropFam` and the map of nerves induced by `Φ`, with projections `t` and `r`. -/

variable {Φ} {C : SSet.{w}} {t : C ⟶ nerve PropFam.{w}} {r : C ⟶ nerve B}
  (sq : IsPullback t r proj.{w} (baseMap Φ))

include sq in
/-- The two projections of a simplex of `C` have the same image in the nerve of pointed finite
sets. -/
theorem proj_app_fst {Δ : SimplexCategoryᵒᵖ} (a : C.obj Δ) :
    proj.app Δ (t.app Δ a) = (baseMap Φ).app Δ (r.app Δ a) :=
  congrArg (fun φ => φ.app Δ a) sq.w

include sq in
/-- The projection from `C` to the nerve of `B` is a coCartesian fibration. -/
theorem isCoCartesianFibration_snd : IsCoCartesianFibration r :=
  .of_isPullback sq isCoCartesianFibration_proj

include sq in
/-- An edge of `C` is coCartesian over the nerve of `B` exactly when its image in the
nerve of the category of finite families of propositions is coCartesian over the nerve of
pointed finite sets. -/
theorem isCoCartesianEdge_snd_iff (e : C _⦋1⦌) :
    IsCoCartesianEdge r e ↔ IsCoCartesianEdge proj.{w} (t.app _ e) := by
  refine ⟨fun he => ?_, fun he => .of_isPullback sq he⟩
  have sq := sq
  have hw : ∀ (Δ : SimplexCategoryᵒᵖ) (a : C.obj Δ),
      proj.app Δ (t.app Δ a) = (baseMap Φ).app Δ (r.app Δ a) :=
    fun Δ a => congrArg (fun φ => φ.app Δ a) sq.w
  obtain ⟨X, Y, f, hf⟩ := ComposableArrows.mk₁_surjective (t.app _ e)
  rw [hf, isCoCartesianEdge_iff]
  intro b
  refine ⟨fun hb => ?_, fun ⟨a, hab, ha⟩ => f.2 a b hab ha⟩
  -- the lift of the morphism to the pushforward
  obtain ⟨e', he't, he'p⟩ := exists_app_of_isPullback sq (Δ := op ⦋1⦌)
    (ComposableArrows.mk₁ (toPush f.1 X.mem)) (r.app _ e)
    ((nerveMap_app_mk₁ index _).trans ((nerveMap_app_mk₁ index f).symm.trans
      ((congrArg (proj.app _) hf).symm.trans (hw _ e))))
  have hs : C.δ 1 e' = C.δ 1 e := by
    apply app_ext_of_isPullback sq
    · rw [δ_naturality_apply, δ_naturality_apply, he't, hf]
      exact ComposableArrows.ext₀ rfl
    · rw [δ_naturality_apply, δ_naturality_apply, he'p]
  obtain ⟨σ, h2, h1, hσ⟩ := he.exists_two_simplex e' hs ((nerve B).σ 1 (r.app _ e))
    (δ_comp_σ_succ_apply 1 _) ((δ_comp_σ_self_apply 1 _).trans he'p.symm)
  have key : (nerve B).δ 0 ((nerve B).σ 1 (r.app _ e)) =
      (nerve B).σ 0 ((nerve B).δ 0 (r.app _ e)) :=
    δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl _
  obtain ⟨h, hh, -⟩ := exists_comp_eq_of_two_simplex index f (toPush f.1 X.mem) (𝟙 _)
    (t.app _ σ)
    ((δ_naturality_apply t 2 σ).symm.trans ((congrArg (t.app _) h2).trans hf))
    ((δ_naturality_apply t 1 σ).symm.trans ((congrArg (t.app _) h1).trans he't))
    (by
      rw [← δ_naturality_apply]
      change proj.app _ _ = _
      rw [hw, δ_naturality_apply, hσ, key, σ_naturality_apply, δ_naturality_apply, ← hw, hf]
      have h0 : (nerve FinPtd.{w}).δ 0 (proj.app _ (ComposableArrows.mk₁ f)) =
          ComposableArrows.mk₀ (index.obj Y) :=
        (congrArg ((nerve FinPtd.{w}).δ 0) (nerveMap_app_mk₁ index f)).trans
          (ComposableArrows.ext₀ rfl)
      exact (congrArg ((nerve FinPtd.{w}).σ 0) h0).trans (nerve.σ₀_mk₀_eq _))
  exact h.2 b b (congrFun hh b) hb

/-- The vertex of `C` given by an object `b` of `B` and a family of propositions indexed
by the points of `Φ b`. -/
noncomputable def pullVertex (b : B) (p : Fin (Φ.obj b).card → Prop) : C _⦋0⦌ :=
  (exists_app_of_isPullback sq (Δ := op ⦋0⦌)
    (ComposableArrows.mk₀ (PropFam.of p)) (ComposableArrows.mk₀ b)
    ((nerveMap_app_mk₀ index _).trans (baseMap_app_mk₀ Φ b).symm)).choose

/-- The family of propositions of the vertex `pullVertex sq b p` is `p`. -/
theorem fst_pullVertex (b : B) (p : Fin (Φ.obj b).card → Prop) :
    t.app _ (pullVertex sq b p) = ComposableArrows.mk₀ (PropFam.of p) :=
  (exists_app_of_isPullback sq (Δ := op ⦋0⦌)
    (ComposableArrows.mk₀ (PropFam.of p)) (ComposableArrows.mk₀ b)
    ((nerveMap_app_mk₀ index _).trans (baseMap_app_mk₀ Φ b).symm)).choose_spec.1

/-- The vertex `pullVertex sq b p` lies over `b`. -/
theorem snd_pullVertex (b : B) (p : Fin (Φ.obj b).card → Prop) :
    r.app _ (pullVertex sq b p) = ComposableArrows.mk₀ b :=
  (exists_app_of_isPullback sq (Δ := op ⦋0⦌)
    (ComposableArrows.mk₀ (PropFam.of p)) (ComposableArrows.mk₀ b)
    ((nerveMap_app_mk₀ index _).trans (baseMap_app_mk₀ Φ b).symm)).choose_spec.2

/-- Different families of propositions over `b` give different vertices of `C`. -/
theorem pullVertex_injective (b : B) :
    Function.Injective (pullVertex sq b) := by
  intro p q h
  have h' := congrArg (fun x => nerveEquiv (t.app _ x)) h
  simp only [fst_pullVertex] at h'
  have h'' : (PropFam.of p : PropFam.{w}) = PropFam.of q := h'
  exact eq_of_heq (Sigma.mk.inj (congrArg ULift.down h'')).2

/-- Every vertex of `C` is given by an object of `B` and a family of propositions. -/
theorem exists_eq_pullVertex (x : C _⦋0⦌) :
    ∃ (b : B) (p : Fin (Φ.obj b).card → Prop), x = pullVertex sq b p := by
  obtain ⟨b, hb⟩ := ComposableArrows.mk₀_surjective (r.app _ x)
  obtain ⟨X, hX⟩ := ComposableArrows.mk₀_surjective (t.app _ x)
  have h := proj_app_fst sq x
  rw [hb, hX] at h
  have h' : index.obj X = Φ.obj b :=
    congrArg (fun s : ComposableArrows FinPtd.{w} 0 => s.obj 0)
      ((nerveMap_app_mk₀ index X).symm.trans (h.trans (baseMap_app_mk₀ Φ b)))
  obtain ⟨⟨m, q⟩⟩ := X
  obtain rfl : m = (Φ.obj b).card := congrArg ULift.down h'
  exact ⟨b, q, app_ext_of_isPullback sq
    (hX.trans (fst_pullVertex sq b q).symm) (hb.trans (snd_pullVertex sq b q).symm)⟩

/-! ### Edges -/

/-- The morphism of families of propositions over a morphism `f` of `B`. -/
def famHom {b b' : B} (f : b ⟶ b') (p : Fin (Φ.obj b).card → Prop)
    (p' : Fin (Φ.obj b').card → Prop) (h : ∀ a a', Φ.map f a = some a' → p a → p' a') :
    (PropFam.of p : PropFam.{w}) ⟶ PropFam.of p' :=
  ⟨Φ.map f, h⟩

/-- The morphism of families of propositions over `f` lies over `Φ f`. -/
theorem proj_mk₁_famHom {b b' : B} (f : b ⟶ b') (p : Fin (Φ.obj b).card → Prop)
    (p' : Fin (Φ.obj b').card → Prop) (h : ∀ a a', Φ.map f a = some a' → p a → p' a') :
    proj.app (op ⦋1⦌) (ComposableArrows.mk₁ (famHom f p p' h)) =
      (baseMap Φ).app (op ⦋1⦌) (ComposableArrows.mk₁ f) :=
  (nerveMap_app_mk₁ index _).trans (baseMap_app_mk₁ Φ f).symm

/-- The edge of `C` over a morphism `f : b ⟶ b'` of `B`, from a family `p` over `b` to a
family `p'` over `b'`. -/
noncomputable def pullEdge {b b' : B} (f : b ⟶ b') (p : Fin (Φ.obj b).card → Prop)
    (p' : Fin (Φ.obj b').card → Prop) (h : ∀ a a', Φ.map f a = some a' → p a → p' a') :
    C _⦋1⦌ :=
  (exists_app_of_isPullback sq (Δ := op ⦋1⦌)
    (ComposableArrows.mk₁ (famHom f p p' h)) (ComposableArrows.mk₁ f)
    (proj_mk₁_famHom f p p' h)).choose

/-- The image of the edge `pullEdge sq f p p' h` in the nerve of the category of finite families
of propositions is the edge of the morphism from `p` to `p'` over `f`. -/
theorem fst_pullEdge {b b' : B} (f : b ⟶ b') (p : Fin (Φ.obj b).card → Prop)
    (p' : Fin (Φ.obj b').card → Prop) (h : ∀ a a', Φ.map f a = some a' → p a → p' a') :
    t.app _ (pullEdge sq f p p' h) = ComposableArrows.mk₁ (famHom f p p' h) :=
  (exists_app_of_isPullback sq (Δ := op ⦋1⦌)
    (ComposableArrows.mk₁ (famHom f p p' h)) (ComposableArrows.mk₁ f)
    (proj_mk₁_famHom f p p' h)).choose_spec.1

/-- The edge `pullEdge sq f p p' h` lies over the edge of `f`. -/
theorem snd_pullEdge {b b' : B} (f : b ⟶ b') (p : Fin (Φ.obj b).card → Prop)
    (p' : Fin (Φ.obj b').card → Prop) (h : ∀ a a', Φ.map f a = some a' → p a → p' a') :
    r.app _ (pullEdge sq f p p' h) = ComposableArrows.mk₁ f :=
  (exists_app_of_isPullback sq (Δ := op ⦋1⦌)
    (ComposableArrows.mk₁ (famHom f p p' h)) (ComposableArrows.mk₁ f)
    (proj_mk₁_famHom f p p' h)).choose_spec.2

/-- The source of the edge `pullEdge sq f p p' h` is the vertex of the family `p`. -/
theorem δ_one_pullEdge {b b' : B} (f : b ⟶ b') (p : Fin (Φ.obj b).card → Prop)
    (p' : Fin (Φ.obj b').card → Prop) (h : ∀ a a', Φ.map f a = some a' → p a → p' a') :
    C.δ 1 (pullEdge sq f p p' h) = pullVertex sq b p := by
  apply app_ext_of_isPullback sq
  · rw [δ_naturality_apply, fst_pullEdge, fst_pullVertex]
    exact ComposableArrows.ext₀ rfl
  · rw [δ_naturality_apply, snd_pullEdge, snd_pullVertex]
    exact ComposableArrows.ext₀ rfl

/-- The target of the edge `pullEdge sq f p p' h` is the vertex of the family `p'`. -/
theorem δ_zero_pullEdge {b b' : B} (f : b ⟶ b') (p : Fin (Φ.obj b).card → Prop)
    (p' : Fin (Φ.obj b').card → Prop) (h : ∀ a a', Φ.map f a = some a' → p a → p' a') :
    C.δ 0 (pullEdge sq f p p' h) = pullVertex sq b' p' := by
  apply app_ext_of_isPullback sq
  · rw [δ_naturality_apply, fst_pullEdge, fst_pullVertex]
    exact ComposableArrows.ext₀ rfl
  · rw [δ_naturality_apply, snd_pullEdge, snd_pullVertex]
    exact ComposableArrows.ext₀ rfl

/-- Every edge of `C` is given by a morphism `f` of `B` and two families of propositions,
the first implying the second along `Φ f`. -/
theorem exists_eq_pullEdge (e : C _⦋1⦌) :
    ∃ (b b' : B) (f : b ⟶ b') (p : Fin (Φ.obj b).card → Prop)
      (p' : Fin (Φ.obj b').card → Prop) (h : ∀ a a', Φ.map f a = some a' → p a → p' a'),
      e = pullEdge sq f p p' h := by
  obtain ⟨b, b', f, hf⟩ := ComposableArrows.mk₁_surjective (r.app _ e)
  obtain ⟨X, Y, φ, hφ⟩ := ComposableArrows.mk₁_surjective (t.app _ e)
  have h := proj_app_fst sq e
  rw [hf, hφ] at h
  have h' : ComposableArrows.mk₁ (index.map φ) = ComposableArrows.mk₁ (Φ.map f) :=
    (nerveMap_app_mk₁ index φ).symm.trans (h.trans (baseMap_app_mk₁ Φ f))
  obtain ⟨h₁, h₂, hφf⟩ := (mk₁_eq_mk₁_iff _ _).1 h'
  obtain ⟨⟨m, q⟩⟩ := X
  obtain ⟨⟨m', q'⟩⟩ := Y
  obtain rfl : m = (Φ.obj b).card := congrArg ULift.down h₁
  obtain rfl : m' = (Φ.obj b').card := congrArg ULift.down h₂
  have e1 : eqToHom h₁ = 𝟙 _ := rfl
  have e2 : eqToHom h₂.symm = 𝟙 _ := rfl
  have hφf' : index.map φ = Φ.map f :=
    hφf.trans ((congrArg₂ (fun a b => a ≫ Φ.map f ≫ b) e1 e2).trans
      ((Category.id_comp _).trans (Category.comp_id _)))
  obtain ⟨α, hα⟩ := φ
  change α = Φ.map f at hφf'
  subst hφf'
  exact ⟨b, b', f, q, q', hα, app_ext_of_isPullback sq
    (hφ.trans (fst_pullEdge sq f q q' hα).symm) (hf.trans (snd_pullEdge sq f q q' hα).symm)⟩

/-- An edge of `C` from the family `p` to the family `p'` over `f` is coCartesian exactly
when `p'` is the pushforward of `p` along `Φ f`. -/
theorem isCoCartesianEdge_pullEdge_iff {b b' : B} (f : b ⟶ b') (p : Fin (Φ.obj b).card → Prop)
    (p' : Fin (Φ.obj b').card → Prop) (h : ∀ a a', Φ.map f a = some a' → p a → p' a') :
    IsCoCartesianEdge r (pullEdge sq f p p' h) ↔
      ∀ a', p' a' ↔ ∃ a, Φ.map f a = some a' ∧ p a := by
  rw [isCoCartesianEdge_snd_iff sq, fst_pullEdge, isCoCartesianEdge_iff]
  rfl

/-- The target of a coCartesian edge of `C` whose source is the vertex of a family `q` over
`b` is the vertex of the pushforward of `q` along the morphism of `B` under the edge. -/
theorem exists_eq_pullVertex_of_isCoCartesianEdge (e : C _⦋1⦌) (he : IsCoCartesianEdge r e)
    {b : B} {q : Fin (Φ.obj b).card → Prop} (h1 : C.δ 1 e = pullVertex sq b q) :
    ∃ (b' : B) (f : b ⟶ b') (q' : Fin (Φ.obj b').card → Prop),
      r.app _ e = ComposableArrows.mk₁ f ∧ C.δ 0 e = pullVertex sq b' q' ∧
        ∀ a', q' a' ↔ ∃ a, Φ.map f a = some a' ∧ q a := by
  obtain ⟨b₁, b₁', f, q₁, q₁', h, rfl⟩ := exists_eq_pullEdge sq e
  rw [δ_one_pullEdge] at h1
  have hb : b₁ = b := congrArg (fun s : ComposableArrows B 0 => s.obj 0)
    ((snd_pullVertex sq b₁ q₁).symm.trans ((congrArg (r.app _) h1).trans (snd_pullVertex sq b q)))
  subst hb
  obtain rfl : q₁ = q := pullVertex_injective sq _ h1
  exact ⟨b₁', f, q₁', snd_pullEdge sq f _ _ h, δ_zero_pullEdge sq f _ _ h,
    (isCoCartesianEdge_pullEdge_iff sq f _ _ h).1 he⟩

/-! ### Maps to `C` -/

include sq in
/-- Two maps to `C` with the same projection to the nerve of `B` that agree on vertices
are equal. -/
theorem pull_hom_ext {K : SSet.{w}} {M M' : K ⟶ C}
    (h : M ≫ r = M' ≫ r) (hv : ∀ k : K _⦋0⦌, M.app _ k = M'.app _ k) :
    M = M' := by
  refine sq.hom_ext ?_ h
  ext Δ s
  have hw : ∀ N : K ⟶ C, (N ≫ t) ≫ proj = (N ≫ r) ≫ baseMap Φ :=
    fun N => by
      rw [Category.assoc, Category.assoc]
      exact congrArg (N ≫ ·) sq.w
  refine composableArrows_ext ?_ fun i => ?_
  · exact congrArg (fun φ => φ.app Δ s) ((hw M).trans ((congrArg (· ≫ baseMap Φ) h).trans
      (hw M').symm))
  · have key : ∀ φ : K ⟶ nerve PropFam.{w}, (φ.app Δ s).obj i =
        (φ.app (op ⦋0⦌) (K.map (SimplexCategory.const ⦋0⦌ Δ.unop i).op s)).obj 0 := fun φ =>
      congrArg (fun t : ComposableArrows PropFam.{w} 0 => t.obj 0)
        (NatTrans.naturality_apply φ (SimplexCategory.const ⦋0⦌ Δ.unop i).op s).symm
    exact (key (M ≫ t)).trans ((congrArg (fun x => ((t.app _ x :
      ComposableArrows PropFam.{w} 0)).obj 0) (hv _)).trans (key (M' ≫ t)).symm)

variable {J : Type w} [Category.{0} J]

/-- The functor to finite families of propositions given by a functor `G` to `B` and families
of propositions over the values of `G ⋙ Φ`, monotone along the morphisms. -/
def famFunctor (G : J ⥤ B) (fam : ∀ j, Fin (Φ.obj (G.obj j)).card → Prop)
    (hfam : ∀ {j j' : J} (f : j ⟶ j') (a a'), Φ.map (G.map f) a = some a' → fam j a → fam j' a') :
    J ⥤ PropFam.{w} where
  obj j := PropFam.of (fam j)
  map f := famHom (G.map f) _ _ (hfam f)
  map_id j := Subtype.ext (by
    change Φ.map (G.map (𝟙 j)) = _
    rw [G.map_id, Φ.map_id]
    rfl)
  map_comp f g := Subtype.ext (by
    change Φ.map (G.map (f ≫ g)) = _
    rw [G.map_comp, Φ.map_comp]
    rfl)

/-- The map to `C` given by a functor `G` to `B` and families of propositions over the
values of `G ⋙ Φ`, monotone along the morphisms. -/
noncomputable def pullMap (G : J ⥤ B) (fam : ∀ j, Fin (Φ.obj (G.obj j)).card → Prop)
    (hfam : ∀ {j j' : J} (f : j ⟶ j') (a a'), Φ.map (G.map f) a = some a' → fam j a → fam j' a') :
    nerve J ⟶ C :=
  sq.lift (nerveMap (famFunctor G fam hfam)) (nerveMap G) rfl

/-- The map to `C` given by families of propositions over `G` lies over the nerve of
`G`. -/
theorem pullMap_comp_snd (G : J ⥤ B) (fam : ∀ j, Fin (Φ.obj (G.obj j)).card → Prop)
    (hfam : ∀ {j j' : J} (f : j ⟶ j') (a a'), Φ.map (G.map f) a = some a' → fam j a → fam j' a') :
    pullMap sq G fam hfam ≫ r = nerveMap G :=
  sq.lift_snd _ _ _

/-- The map to `C` given by families of propositions over `G`, followed by the projection
to the nerve of the category of finite families of propositions, is the nerve of the functor
of these families. -/
theorem pullMap_comp_fst (G : J ⥤ B) (fam : ∀ j, Fin (Φ.obj (G.obj j)).card → Prop)
    (hfam : ∀ {j j' : J} (f : j ⟶ j') (a a'), Φ.map (G.map f) a = some a' → fam j a → fam j' a') :
    pullMap sq G fam hfam ≫ t = nerveMap (famFunctor G fam hfam) :=
  sq.lift_fst _ _ _

/-- The map to `C` given by families of propositions over `G` sends the vertex of `j` to
the vertex of the family at `j`. -/
theorem pullMap_app_mk₀ (G : J ⥤ B) (fam : ∀ j, Fin (Φ.obj (G.obj j)).card → Prop)
    (hfam : ∀ {j j' : J} (f : j ⟶ j') (a a'), Φ.map (G.map f) a = some a' → fam j a → fam j' a')
    (j : J) :
    (pullMap sq G fam hfam).app (op ⦋0⦌) (ComposableArrows.mk₀ j) = pullVertex sq (G.obj j) (fam j) := by
  apply app_ext_of_isPullback sq
  · rw [fst_pullVertex]
    exact (congrArg (fun φ => φ.app (op ⦋0⦌) (ComposableArrows.mk₀ j))
      (pullMap_comp_fst sq G fam hfam)).trans (nerveMap_app_mk₀ _ j)
  · rw [snd_pullVertex]
    exact (congrArg (fun φ => φ.app (op ⦋0⦌) (ComposableArrows.mk₀ j))
      (pullMap_comp_snd sq G fam hfam)).trans (nerveMap_app_mk₀ _ j)

/-- The map to `C` given by families of propositions over `G` sends the edge of
`f : j ⟶ j'` to the edge over `G f` from the family at `j` to the family at `j'`. -/
theorem pullMap_app_mk₁ (G : J ⥤ B) (fam : ∀ j, Fin (Φ.obj (G.obj j)).card → Prop)
    (hfam : ∀ {j j' : J} (f : j ⟶ j') (a a'), Φ.map (G.map f) a = some a' → fam j a → fam j' a')
    {j j' : J} (f : j ⟶ j') :
    (pullMap sq G fam hfam).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      pullEdge sq (G.map f) (fam j) (fam j') (hfam f) := by
  apply app_ext_of_isPullback sq
  · rw [fst_pullEdge]
    exact (congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f))
      (pullMap_comp_fst sq G fam hfam)).trans (nerveMap_app_mk₁ _ f)
  · rw [snd_pullEdge]
    exact (congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f))
      (pullMap_comp_snd sq G fam hfam)).trans (nerveMap_app_mk₁ _ f)

/-- Every map from the nerve of a category to `C` lying over the nerve of a functor `G` is
given by families of propositions over the values of `G ⋙ Φ`. -/
theorem exists_eq_pullMap (G : J ⥤ B) (M : nerve J ⟶ C) (hM : M ≫ r = nerveMap G) :
    ∃ (fam : ∀ j, Fin (Φ.obj (G.obj j)).card → Prop)
      (hfam : ∀ {j j' : J} (f : j ⟶ j') (a a'),
        Φ.map (G.map f) a = some a' → fam j a → fam j' a'),
      M = pullMap sq G fam hfam := by
  have hMapp : ∀ {Δ : SimplexCategoryᵒᵖ} (s : (nerve J).obj Δ),
      r.app Δ (M.app Δ s) = (nerveMap G).app Δ s :=
    fun s => congrArg (fun φ => φ.app _ s) hM
  have hex : ∀ j : J, ∃ p : Fin (Φ.obj (G.obj j)).card → Prop,
      M.app (op ⦋0⦌) (ComposableArrows.mk₀ j) = pullVertex sq (G.obj j) p := by
    intro j
    obtain ⟨b, p, hbp⟩ := exists_eq_pullVertex sq (M.app (op ⦋0⦌) (ComposableArrows.mk₀ j))
    have hb := hMapp (Δ := op ⦋0⦌) (ComposableArrows.mk₀ j)
    rw [hbp, snd_pullVertex] at hb
    obtain rfl : b = G.obj j :=
      congrArg (fun s : ComposableArrows B 0 => s.obj 0) (hb.trans (nerveMap_app_mk₀ G j))
    exact ⟨p, hbp⟩
  choose fam hfam using hex
  have hmono : ∀ {j j' : J} (f : j ⟶ j') (a a'),
      Φ.map (G.map f) a = some a' → fam j a → fam j' a' := by
    intro j j' f
    obtain ⟨b, b', f', p, p', h, he⟩ :=
      exists_eq_pullEdge sq (M.app (op ⦋1⦌) (ComposableArrows.mk₁ f))
    have hb := hMapp (Δ := op ⦋1⦌) (ComposableArrows.mk₁ f)
    rw [he, snd_pullEdge] at hb
    obtain ⟨h₁, h₂, hf'⟩ := (mk₁_eq_mk₁_iff _ _).1 (hb.trans (nerveMap_app_mk₁ G f))
    subst h₁ h₂
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hf'
    subst hf'
    have d1 : C.δ 1 (M.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
        M.app (op ⦋0⦌) (ComposableArrows.mk₀ j) :=
      (δ_naturality_apply M 1 _).symm.trans (congrArg (M.app _) (ComposableArrows.ext₀ rfl))
    have d0 : C.δ 0 (M.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
        M.app (op ⦋0⦌) (ComposableArrows.mk₀ j') :=
      (δ_naturality_apply M 0 _).symm.trans (congrArg (M.app _) (ComposableArrows.ext₀ rfl))
    have h1 : pullVertex sq (G.obj j) p = pullVertex sq (G.obj j) (fam j) :=
      (δ_one_pullEdge sq (G.map f) p p' h).symm.trans
        ((congrArg (C.δ 1) he).symm.trans (d1.trans (hfam j)))
    have h0 : pullVertex sq (G.obj j') p' = pullVertex sq (G.obj j') (fam j') :=
      (δ_zero_pullEdge sq (G.map f) p p' h).symm.trans
        ((congrArg (C.δ 0) he).symm.trans (d0.trans (hfam j')))
    rw [← pullVertex_injective sq _ h1, ← pullVertex_injective sq _ h0]
    exact h
  refine ⟨fam, hmono, pull_hom_ext sq (hM.trans (pullMap_comp_snd sq G fam hmono).symm) fun k => ?_⟩
  obtain ⟨j, rfl⟩ := ComposableArrows.mk₀_surjective k
  rw [hfam j, pullMap_app_mk₀]

/-! ### Fibres -/

/-- The vertex of the nerve of a category given by an object. -/
def _root_.InfinityCat.nerveVertex {B : Type u} [Category.{v} B] (b : B) : (nerve B) _⦋0⦌ :=
  nerveEquiv.symm b

/-- The fibre of `C` over an object `b` with `Φ b = ⟨m⟩` is the fibre of the finite
families of propositions over `⟨m⟩`. -/
noncomputable def pullFibreIsoProj (b : B) (m : ℕ) (hm : (Φ.obj b).card = m) :
    (fibre r (nerveVertex b) : SSet.{w}) ≅ (fibre proj.{w} (NFin.pt m) : SSet.{w}) :=
  have hv : (baseMap Φ).app (op ⦋0⦌) (nerveVertex b) = NFin.pt m :=
    (baseMap_app_mk₀ Φ b).trans (congrArg (fun k => NFin.pt.{w} k) hm)
  have h1 : ((fibre r (nerveVertex b)).ι ≫ t) ≫ proj =
      const (NFin.pt m) :=
    (Category.assoc _ _ _).trans
      ((congrArg ((fibre r (nerveVertex b)).ι ≫ ·) sq.w).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ baseMap Φ) (fibre_ι_comp r (nerveVertex b))).trans
            ((const_comp _ _).trans (congrArg (fun v => const v) hv)))))
  have h2 : (fibre proj.{w} (NFin.pt m)).ι ≫ proj =
      const (nerveVertex b) ≫ baseMap Φ :=
    (fibre_ι_comp proj (NFin.pt m)).trans
      ((congrArg (fun v => const v) hv).symm.trans (const_comp _ _).symm)
  { hom := Subcomplex.lift ((fibre r (nerveVertex b)).ι ≫ t)
      (range_le_fibre proj _ _ h1)
    inv := Subcomplex.lift (sq.lift (fibre proj.{w} (NFin.pt m)).ι
        (const (nerveVertex b)) h2)
      (range_le_fibre r _ _ (sq.lift_snd _ _ _))
    hom_inv_id := by
      rw [← cancel_mono (fibre r (nerveVertex b)).ι, Category.assoc,
        Subcomplex.lift_ι, Category.id_comp]
      apply sq.hom_ext
      · rw [Category.assoc, sq.lift_fst, Subcomplex.lift_ι]
      · rw [Category.assoc, sq.lift_snd, comp_const, fibre_ι_comp]
    inv_hom_id := by
      rw [← cancel_mono (fibre proj.{w} (NFin.pt m)).ι, Category.assoc, Subcomplex.lift_ι,
        ← Category.assoc, Subcomplex.lift_ι, sq.lift_fst, Category.id_comp] }

/-- The isomorphism from the fibre of `C` over `b` to the fibre of the finite families of
propositions is induced by the projection. -/
theorem pullFibreIsoProj_hom_ι (b : B) (m : ℕ) (hm : (Φ.obj b).card = m) :
    (pullFibreIsoProj sq b m hm).hom ≫ (fibre proj.{w} (NFin.pt m)).ι =
      (fibre r (nerveVertex b)).ι ≫ t := by
  dsimp only [pullFibreIsoProj]
  rw [Subcomplex.lift_ι]

/-- The inverse of the isomorphism from the fibre of `C` over `b`, followed by the
projection, is the inclusion of the fibre of the finite families of propositions. -/
theorem pullFibreIsoProj_inv_ι (b : B) (m : ℕ) (hm : (Φ.obj b).card = m) :
    (pullFibreIsoProj sq b m hm).inv ≫ (fibre r (nerveVertex b)).ι ≫ t =
      (fibre proj.{w} (NFin.pt m)).ι := by
  rw [← pullFibreIsoProj_hom_ι sq b m hm, Iso.inv_hom_id_assoc]

/-- A vertex of the fibre of `C` over `b` is given by a family of propositions indexed
by `Φ b`. -/
theorem exists_eq_pullVertex_of_fibre (b : B)
    (x : (fibre r (nerveVertex b) : SSet.{w}) _⦋0⦌) :
    ∃ p : Fin (Φ.obj b).card → Prop, x.1 = pullVertex sq b p := by
  obtain ⟨b', p, hx⟩ := exists_eq_pullVertex sq x.1
  have h := (vertex_mem_fibre_iff r (nerveVertex b) x.1).1 x.2
  rw [hx, snd_pullVertex] at h
  obtain rfl : b' = b := congrArg (fun s : ComposableArrows B 0 => s.obj 0) h
  exact ⟨p, hx⟩

/-- The vertex of the fibre of `C` over `b` given by a family of propositions. -/
noncomputable def fibreVertex (b : B) (p : Fin (Φ.obj b).card → Prop) :
    (fibre r (nerveVertex b) : SSet.{w}) _⦋0⦌ :=
  ⟨pullVertex sq b p, (vertex_mem_fibre_iff _ _ _).2 (snd_pullVertex sq b p)⟩

/-- Every vertex of the fibre of `C` over `b` is the vertex of a family of propositions
indexed by the points of `Φ b`. -/
theorem exists_eq_fibreVertex (b : B)
    (x : (fibre r (nerveVertex b) : SSet.{w}) _⦋0⦌) :
    ∃ p : Fin (Φ.obj b).card → Prop, x = fibreVertex sq b p := by
  obtain ⟨p, hp⟩ := exists_eq_pullVertex_of_fibre sq b x
  exact ⟨p, Subtype.ext hp⟩

/-- Different families of propositions give different vertices of the fibre over `b`. -/
theorem fibreVertex_injective (b : B) : Function.Injective (fibreVertex sq b) :=
  fun _ _ h => pullVertex_injective sq b (congrArg Subtype.val h)

/-! ### Functors associated to an edge -/

/-- The fibre of `C` over `b` is the nerve of the poset of families of propositions
indexed by `Φ b`. -/
noncomputable def pullFibreIso (b : B) :
    nerve (Fibre.{w} (Φ.obj b).card) ≅ (fibre r (nerveVertex b) : SSet.{w}) :=
  fibreIso _ ≪≫ (pullFibreIsoProj sq b _ rfl).symm

/-- The isomorphism from the nerve of the poset of families onto the fibre of `C` over
`b`, followed by the projection, is the nerve of the inclusion of the families. -/
theorem pullFibreIso_hom_ι (b : B) :
    (pullFibreIso sq b).hom ≫ (fibre r (nerveVertex b)).ι ≫ t =
      nerveMap (fibreIncl _) := by
  dsimp only [pullFibreIso, Iso.trans_hom, Iso.symm_hom]
  rw [Category.assoc, pullFibreIsoProj_inv_ι, fibreIso_hom_ι]

/-- The isomorphism onto the fibre of `C` over `b` sends a family of propositions to its
vertex. -/
theorem pullFibreIso_hom_app (b : B) (p : Fin (Φ.obj b).card → Prop) :
    (pullFibreIso sq b).hom.app (op ⦋0⦌) (ComposableArrows.mk₀ ⟨p⟩) = fibreVertex sq b p := by
  refine Subtype.ext (app_ext_of_isPullback sq ?_ ?_)
  · refine (congrArg (fun φ => φ.app (op ⦋0⦌) (ComposableArrows.mk₀ (⟨p⟩ : Fibre.{w} _)))
      (pullFibreIso_hom_ι sq b)).trans ?_
    exact (nerveMap_app_mk₀ _ _).trans (fst_pullVertex sq b p).symm
  · exact ((vertex_mem_fibre_iff r (nerveVertex b) _).1
      ((pullFibreIso sq b).hom.app (op ⦋0⦌) (ComposableArrows.mk₀ ⟨p⟩)).2).trans
        (snd_pullVertex sq b p).symm

/-- The map between the fibres of `C` given by pushforward along `Φ f`. -/
noncomputable def pullPushMap {b b' : B} (f : b ⟶ b') :
    (fibre r (nerveVertex b) : SSet.{w}) ⟶ fibre r (nerveVertex b') :=
  (pullFibreIso sq b).inv ≫ nerveMap (pushFunctor (Φ.map f)) ≫ (pullFibreIso sq b').hom

/-- The pushforward map between the fibres sends the vertex of a family `p` to the vertex of
the pushforward of `p` along `Φ f`. -/
theorem pullPushMap_app_fibreVertex {b b' : B} (f : b ⟶ b') (p : Fin (Φ.obj b).card → Prop) :
    (pullPushMap sq f).app (op ⦋0⦌) (fibreVertex sq b p) = fibreVertex sq b' (push (Φ.map f) p) := by
  rw [← pullFibreIso_hom_app sq b p, ← pullFibreIso_hom_app sq b' (push (Φ.map f) p)]
  change ((pullFibreIso sq b).hom ≫ pullPushMap sq f).app _ _ = _
  rw [pullPushMap, Iso.hom_inv_id_assoc]
  rfl

/-- Pushforward along `Φ f` is a functor associated to the edge of `f`. -/
theorem isAssociatedFunctor_pullPushMap {b b' : B} (f : b ⟶ b') :
    IsAssociatedFunctor r (s := nerveVertex b) (t := nerveVertex b')
      (nerve.edgeMk f) (pullPushMap sq f) := by
  have hedge : (baseMap Φ).app (op ⦋1⦌) (nerve.edgeMk f).edge =
      (ComposableArrows.mk₁ (Φ.map f) : NFin.{w} _⦋1⦌) := baseMap_app_mk₁ Φ f
  have hcomp : (((pullFibreIso sq b).inv ▷ Δ[1]) ≫
      nerveHomotopy (pushTransformation.{w} (Φ.map f))) ≫ proj =
      (snd _ Δ[1] ≫ yonedaEquiv.symm (nerve.edgeMk f).edge) ≫ baseMap Φ := by
    rw [Category.assoc, Category.assoc, yonedaEquiv_symm_comp, hedge]
    exact (congrArg (((pullFibreIso sq b).inv ▷ Δ[1]) ≫ ·)
      (nerveHomotopy_comp_nerveMap (pushTransformation.{w} (Φ.map f)) index (Φ.map f)
        (transformationFunctor_pushTransformation_comp_index (Φ.map f)))).trans
          (whiskerRight_snd_assoc (pullFibreIso sq b).inv Δ[1] _)
  refine ⟨sq.lift _ _ hcomp, ⟨sq.lift_snd _ _ _, fun k => ?_⟩, ?_, ?_⟩
  · refine IsCoCartesianEdge.of_isPullback sq ?_
    rw [← component_comp, sq.lift_fst]
    have hk : CartesianMonoidalCategory.lift (const k) (𝟙 Δ[1]) ≫
        ((pullFibreIso sq b).inv ▷ Δ[1]) ≫ nerveHomotopy (pushTransformation.{w} (Φ.map f)) =
        CartesianMonoidalCategory.lift
          (const (nerveEquiv.symm (nerveEquiv ((pullFibreIso sq b).inv.app _ k))))
          (𝟙 Δ[1]) ≫ nerveHomotopy (pushTransformation.{w} (Φ.map f)) := by
      rw [← Category.assoc, lift_whiskerRight, const_comp]
      exact congrArg (fun x => CartesianMonoidalCategory.lift (const x) (𝟙 Δ[1]) ≫
        nerveHomotopy (pushTransformation.{w} (Φ.map f))) (nerveEquiv.symm_apply_apply _).symm
    rw [hk, component_nerveHomotopy]
    exact isCoCartesianEdge_toPush _ _
  · apply sq.hom_ext
    · rw [Category.assoc, sq.lift_fst, ← Category.assoc, ι₀_comp, Category.assoc,
        ι₀_nerveHomotopy, ← pullFibreIso_hom_ι sq b, Iso.inv_hom_id_assoc]
    · rw [Category.assoc, sq.lift_snd, ι₀_snd_yonedaEquiv_symm, fibre_ι_comp,
        (nerve.edgeMk f).src_eq]
      rfl
  · apply sq.hom_ext
    · rw [Category.assoc, sq.lift_fst, ← Category.assoc, ι₁_comp, Category.assoc,
        ι₁_nerveHomotopy, pullPushMap]
      simp only [Category.assoc]
      rw [pullFibreIso_hom_ι sq b']
      rfl
    · rw [Category.assoc, sq.lift_snd, ι₁_snd_yonedaEquiv_symm]
      simp only [Category.assoc]
      rw [fibre_ι_comp, comp_const, (nerve.edgeMk f).tgt_eq]
      rfl

/-- A functor associated to the edge of `f` sends the family `p` to its pushforward along
`Φ f`. -/
theorem _root_.InfinityCat.IsAssociatedFunctor.app_fibreVertex {b b' : B} {f : b ⟶ b'}
    {F : (fibre r (nerveVertex b) : SSet.{w}) ⟶ fibre r (nerveVertex b')}
    (hF : IsAssociatedFunctor r (s := nerveVertex b) (t := nerveVertex b')
      (nerve.edgeMk f) F) (p : Fin (Φ.obj b).card → Prop) :
    F.app (op ⦋0⦌) (fibreVertex sq b p) = fibreVertex sq b' (push (Φ.map f) p) := by
  obtain ⟨e, h1, h0, hp, he⟩ := hF.exists_isCoCartesianEdge (fibreVertex sq b p)
  obtain ⟨b₁, b₁', f', q, q', h, rfl⟩ := exists_eq_pullEdge sq e
  rw [snd_pullEdge] at hp
  obtain ⟨h₁, h₂, hf'⟩ := (mk₁_eq_mk₁_iff _ _).1 hp
  subst h₁ h₂
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hf'
  subst hf'
  rw [δ_one_pullEdge] at h1
  rw [δ_zero_pullEdge] at h0
  obtain rfl : q = p := pullVertex_injective sq _ h1
  have hq' : q' = push (Φ.map f') q :=
    funext fun a' => propext ((isCoCartesianEdge_pullEdge_iff sq f' q q' h).1 he a')
  subst hq'
  exact Subtype.ext h0.symm

/-- Pushforward along `Φ f` is the only functor associated to the edge of `f`. -/
theorem isAssociatedFunctor_snd_iff {b b' : B} (f : b ⟶ b')
    (F : (fibre r (nerveVertex b) : SSet.{w}) ⟶ fibre r (nerveVertex b')) :
    IsAssociatedFunctor r (s := nerveVertex b) (t := nerveVertex b')
      (nerve.edgeMk f) F ↔ F = pullPushMap sq f := by
  refine ⟨fun hF => ?_, fun h => h ▸ isAssociatedFunctor_pullPushMap sq f⟩
  have key : ∀ x, F.app _ x = (pullPushMap sq f).app _ x := fun x => by
    obtain ⟨p, rfl⟩ := exists_eq_fibreVertex sq b x
    rw [hF.app_fibreVertex, pullPushMap_app_fibreVertex]
  have : Quiver.IsThin (Fibre.{w} (Φ.obj b').card) := fun _ _ => inferInstance
  rw [← cancel_mono (pullFibreIso sq b').inv]
  exact nerve_hom_ext_of_isThin fun x => congrArg ((pullFibreIso sq b').inv.app _) (key x)

/-! ### The Segal condition -/

/-- Let `α i`, for `i` in a type `ι` in bijection with the points of `⟨N⟩` other than the base
point, be pointed maps from `⟨N⟩` to a pointed set with one point other than the base point,
the map `α i` keeping exactly the point attached to `i`.  Then the pushforwards along the `α i`
identify the poset of families of `N` propositions with the product of `ι` copies of the poset
of families of one proposition. -/
theorem isIso_pi_lift_nerveMap_pushFunctor {ι : Type} {N N₀ : ℕ} (h₀ : N₀ = 1) (e : ι ≃ Fin N)
    (α : ι → Fin N → Option (Fin N₀)) (hα : ∀ i a, (α i a).isSome ↔ a = e i)
    [HasProduct fun _ : ι => nerve (Fibre.{w} N₀)] :
    IsIso (Pi.lift fun i : ι => nerveMap (pushFunctor.{w} (α i))) := by
  subst h₀
  have hα' : ∀ i, α i = FinPtd.rho.{w} N (e i) := by
    intro i
    funext a
    by_cases h : a = e i
    · rw [FinPtd.rho, if_pos h]
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((hα i a).2 h)
      rw [hx, Subsingleton.elim x 0]
    · rw [FinPtd.rho, if_neg h]
      exact Option.not_isSome_iff_eq_none.1 fun h' => h ((hα i a).1 h')
  have h1 : IsIso (Pi.lift fun j : Fin N => nerveMap (memberFunctor.{w} N j)) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro Δ
    exact (isIso_iff_bijective _).2 (segal_app_bijective N Δ)
  have h2 : IsIso (Pi.lift fun i : ι => Pi.π (fun _ : Fin N => nerve (Fibre.{w} 1)) (e i)) :=
    ⟨Pi.lift fun j : Fin N => Pi.π (fun _ : ι => nerve (Fibre.{w} 1)) (e.symm j), by
      refine Limits.Pi.hom_ext _ _ fun j => ?_
      rw [Category.assoc, Pi.lift_π, Pi.lift_π, Category.id_comp, e.apply_symm_apply], by
      refine Limits.Pi.hom_ext _ _ fun i => ?_
      rw [Category.assoc, Pi.lift_π, Pi.lift_π, Category.id_comp, e.symm_apply_apply]⟩
  have h3 : (Pi.lift fun i : ι => nerveMap (pushFunctor.{w} (α i))) =
      (Pi.lift fun j : Fin N => nerveMap (memberFunctor.{w} N j)) ≫
        Pi.lift fun i : ι => Pi.π (fun _ : Fin N => nerve (Fibre.{w} 1)) (e i) := by
    refine Limits.Pi.hom_ext _ _ fun i => ?_
    rw [Category.assoc, Pi.lift_π, Pi.lift_π, Pi.lift_π, hα' i]
  rw [h3]
  infer_instance

include sq in
/-- The Segal condition for `C`: let `f i : b ⟶ b₀`, for `i` in a type `ι` in bijection
with the points of `Φ b`, be morphisms to an object `b₀` with `Φ b₀ = ⟨1⟩` such that `Φ (f i)`
keeps exactly the point attached to `i`.  Then the functors associated to the edges of the
`f i` exhibit the fibre over `b` as the product of `ι` copies of the fibre over `b₀`. -/
theorem exists_isAssociatedFunctor_snd {ι : Type} (b b₀ : B) (h₀ : (Φ.obj b₀).card = 1)
    (e : ι ≃ Fin (Φ.obj b).card) (f : ι → (b ⟶ b₀))
    (hf : ∀ i a, (Φ.map (f i) a).isSome ↔ a = e i)
    [HasProduct fun _ : ι => nerve (Fibre.{w} (Φ.obj b₀).card)]
    [HasProduct fun _ : ι => (fibre r (nerveVertex b₀) : SSet.{w})] :
    ∃ F : ι → ((fibre r (nerveVertex b) : SSet.{w}) ⟶
        fibre r (nerveVertex b₀)),
      (∀ i, IsAssociatedFunctor r (s := nerveVertex b) (t := nerveVertex b₀)
        (nerve.edgeMk (f i)) (F i)) ∧ IsEquivalence (Pi.lift F) := by
  refine ⟨fun i => pullPushMap sq (f i), fun i => isAssociatedFunctor_pullPushMap sq (f i), ?_⟩
  have h1 := isIso_pi_lift_nerveMap_pushFunctor.{w} h₀ e (fun i => Φ.map (f i)) hf
  have h2 : (Pi.lift fun i : ι => pullPushMap sq (f i)) =
      (pullFibreIso sq b).inv ≫ (Pi.lift fun i : ι => nerveMap (pushFunctor.{w} (Φ.map (f i)))) ≫
        Limits.Pi.map (fun _ : ι => (pullFibreIso sq b₀).hom) := by
    refine Limits.Pi.hom_ext _ _ fun i => ?_
    simp [pullPushMap]
  rw [h2]
  have : InnerFibration r := (isCoCartesianFibration_snd sq).1
  exact isEquivalence_of_isIso _

/-! ### Thin fibres -/

/-- The truth value of a vertex of a fibre of `C`: the disjunction of the members of its
family. -/
def fibreVal (t : C ⟶ nerve PropFam.{w}) {r : C ⟶ nerve B} (b : B)
    (z : (fibre r (nerveVertex b) : SSet.{w}) _⦋0⦌) : Prop :=
  (nerveEquiv (t.app _ z.1)).any

/-- The truth value of the vertex of a family `p` is the disjunction of the members of `p`. -/
theorem fibreVal_fibreVertex (b : B) (p : Fin (Φ.obj b).card → Prop) :
    fibreVal t b (fibreVertex sq b p) ↔ ∃ a, p a := by
  change (nerveEquiv (t.app _ (pullVertex sq b p))).any ↔ _
  rw [fst_pullVertex]
  rfl

include sq in
/-- The fibre of `C` over an object `b₀` with `Φ b₀ = ⟨1⟩` is thin: it is the nerve of the
poset of truth values. -/
theorem isThin_fibre (b₀ : B) (h₀ : (Φ.obj b₀).card = 1) :
    IsThin (fibre r (nerveVertex b₀) : SSet.{w}) (fibreVal t b₀) fun _ => True := by
  have h := isThin.{w}.of_iso (pullFibreIsoProj sq b₀ 1 h₀)
  have hval : (fun z => val ((pullFibreIsoProj sq b₀ 1 h₀).hom.app _ z)) = fibreVal t b₀ := by
    funext z
    exact congrArg (fun φ : (fibre r (nerveVertex b₀) : SSet.{w}) ⟶ nerve PropFam.{w} =>
      (nerveEquiv (φ.app _ z)).any) (pullFibreIsoProj_hom_ι sq b₀ 1 h₀)
  rw [hval] at h
  exact h

end PropFam

end InfinityCat
