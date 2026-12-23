import Canon.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.Anodyne
import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Extending homotopy coherent families

Let `α : F' ⟶ F` be a levelwise monomorphism of diagrams of simplicial sets, `L` a subcomplex of
`K` whose inclusion is anodyne and `G` a diagram of Kan complexes. A coherent family from `F'`
to `G` with parameters in `K` and one from `F` to `G` with parameters in `L` that agree on `F'`
and `L` are restrictions of one coherent family from `F` to `G` with parameters in `K`.

The family is built by induction on the length of the chains. The map of a chain with an identity
among the arrows that a degeneracy collapses is forced. The map of any other chain is given on
the boundary of its simplex by the maps of its faces, so that it is a lift against an anodyne
extension into a Kan complex.

## Main results

* `HigherCat.exists_extension_of_three`: maps given on three parts of a triple product extend.
* `HigherCat.CoherentFamily.exists_extension`: the extension of coherent families.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u

namespace HigherCat

/-! ### One lifting step -/

section Three

variable {A B T K Y : SSet.{u}} (i : A ⟶ B) (S : T.Subcomplex) (L : K.Subcomplex)

/-- The union of the three parts of `B ⊗ T ⊗ K` over the image of `i`, over `S` and over `L`. -/
noncomputable def threeParts : (B ⊗ T ⊗ K).Subcomplex :=
  (SSet.Subcomplex.range i).unionProd (S.unionProd L)

variable {i S L}

/-- A simplex lies in the union when one of its coordinates lies in the corresponding part. -/
theorem mem_threeParts_iff {n : SimplexCategoryᵒᵖ} (x : (B ⊗ T ⊗ K).obj n) :
    x ∈ (threeParts i S L).obj n ↔
      x.2.1 ∈ S.obj n ∨ x.2.2 ∈ L.obj n ∨ x.1 ∈ Set.range (i.app n) := by
  refine (SSet.Subcomplex.mem_unionProd_iff _ _ x).trans ?_
  refine (or_congr (SSet.Subcomplex.mem_unionProd_iff S L x.2) Iff.rfl).trans ?_
  constructor
  · rintro ((h | h) | h)
    exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr h)]
  · rintro (h | h | h)
    exacts [Or.inl (Or.inr h), Or.inl (Or.inl h), Or.inr h]

/-- Maps into a Kan complex given on the three parts of a triple product, agreeing where two
parts meet, extend to the product when the inclusion of the third factor is anodyne. -/
theorem exists_extension_of_three [Mono i] [SSet.KanComplex Y]
    (hL : SSet.anodyneExtensions L.ι)
    (a : A ⊗ T ⊗ K ⟶ Y) (b : B ⊗ (S : SSet.{u}) ⊗ K ⟶ Y) (c : B ⊗ T ⊗ (L : SSet.{u}) ⟶ Y)
    (hab : ∀ n (x : A.obj n) (s : (S : SSet.{u}).obj n) (κ : K.obj n),
      a.app n (x, (s.1, κ)) = b.app n (i.app n x, (s, κ)))
    (hac : ∀ n (x : A.obj n) (t : T.obj n) (l : (L : SSet.{u}).obj n),
      a.app n (x, (t, l.1)) = c.app n (i.app n x, (t, l)))
    (hbc : ∀ n (y : B.obj n) (s : (S : SSet.{u}).obj n) (l : (L : SSet.{u}).obj n),
      b.app n (y, (s, l.1)) = c.app n (y, (s.1, l))) :
    ∃ v : B ⊗ T ⊗ K ⟶ Y, i ▷ _ ≫ v = a ∧ B ◁ (S.ι ▷ K) ≫ v = b ∧ B ◁ (T ◁ L.ι) ≫ v = c := by
  classical
  have hi : ∀ n, Function.Injective (i.app n) := fun n =>
    (CategoryTheory.mono_iff_injective _).1 inferInstance
  let val : ∀ n, ((threeParts i S L : SSet.{u})).obj n → Y.obj n := fun n w =>
    if hs : w.1.2.1 ∈ S.obj n then b.app n (w.1.1, (⟨_, hs⟩, w.1.2.2))
    else if hl : w.1.2.2 ∈ L.obj n then c.app n (w.1.1, (w.1.2.1, ⟨_, hl⟩))
    else a.app n ((((mem_threeParts_iff w.1).1 w.2).resolve_left hs).resolve_left hl |>.choose,
      (w.1.2.1, w.1.2.2))
  have valS : ∀ n (w : ((threeParts i S L : SSet.{u})).obj n) (hs : w.1.2.1 ∈ S.obj n),
      val n w = b.app n (w.1.1, (⟨_, hs⟩, w.1.2.2)) := fun n w hs => dif_pos hs
  have valL : ∀ n (w : ((threeParts i S L : SSet.{u})).obj n) (hl : w.1.2.2 ∈ L.obj n),
      val n w = c.app n (w.1.1, (w.1.2.1, ⟨_, hl⟩)) := fun n w hl => by
    by_cases hs : w.1.2.1 ∈ S.obj n
    · exact (valS n w hs).trans (hbc n w.1.1 ⟨_, hs⟩ ⟨_, hl⟩)
    · exact (dif_neg hs).trans (dif_pos hl)
  have valA : ∀ n (w : ((threeParts i S L : SSet.{u})).obj n) (x : A.obj n),
      i.app n x = w.1.1 → val n w = a.app n (x, (w.1.2.1, w.1.2.2)) := fun n w x hx => by
    by_cases hs : w.1.2.1 ∈ S.obj n
    · rw [valS n w hs, ← hx]
      exact (hab n x ⟨_, hs⟩ _).symm
    by_cases hl : w.1.2.2 ∈ L.obj n
    · rw [valL n w hl, ← hx]
      exact (hac n x _ ⟨_, hl⟩).symm
    refine (dif_neg hs).trans ((dif_neg hl).trans ?_)
    have := ((((mem_threeParts_iff w.1).1 w.2).resolve_left hs).resolve_left hl).choose_spec
    exact congrArg (fun x' => a.app n (x', (w.1.2.1, w.1.2.2))) (hi n (this.trans hx.symm))
  let glue : (threeParts i S L : SSet.{u}) ⟶ Y :=
    { app := fun n => ↾(val n)
      naturality := fun n n' f => by
        refine ConcreteCategory.hom_ext _ _ fun w => ?_
        change val n' ((threeParts i S L : SSet.{u}).map f w) = Y.map f (val n w)
        rcases (mem_threeParts_iff w.1).1 w.2 with hs | hl | ⟨x, hx⟩
        · rw [valS n w hs]
          exact (valS n' _ (by exact S.map f hs)).trans
            (NatTrans.naturality_apply b f ((w.1.1, (⟨_, hs⟩, w.1.2.2)) :
              (B ⊗ (S : SSet.{u}) ⊗ K).obj n))
        · rw [valL n w hl]
          exact (valL n' _ (by exact L.map f hl)).trans
            (NatTrans.naturality_apply c f ((w.1.1, (w.1.2.1, ⟨_, hl⟩)) :
              (B ⊗ T ⊗ (L : SSet.{u})).obj n))
        · rw [valA n w x hx]
          refine (valA n' _ (A.map f x) ?_).trans
            (NatTrans.naturality_apply a f ((x, (w.1.2.1, w.1.2.2)) : (A ⊗ T ⊗ K).obj n))
          exact (NatTrans.naturality_apply i f x).trans (congrArg (B.map f) hx) }
  obtain ⟨v, hv⟩ := exists_extension_of_anodyneExtensions
    (SSet.anodyneExtensions_unionProd_ι (SSet.Subcomplex.range i) (S.unionProd L)
      (SSet.anodyneExtensions_unionProd_ι S L hL)) glue
  have key : ∀ n (w : (B ⊗ T ⊗ K).obj n) (hw : w ∈ (threeParts i S L).obj n),
      v.app n w = val n ⟨w, hw⟩ := fun n w hw => congrArg (fun g => g.app n ⟨w, hw⟩) hv
  refine ⟨v, ?_, ?_, ?_⟩
  · ext n ⟨x, t, κ⟩
    exact (key n (i.app n x, (t, κ))
      ((mem_threeParts_iff _).2 (Or.inr (Or.inr ⟨x, rfl⟩)))).trans (valA n _ x rfl)
  · ext n ⟨y, s, κ⟩
    exact (key n (y, (s.1, κ)) ((mem_threeParts_iff _).2 (Or.inl s.2))).trans (valS n _ s.2)
  · ext n ⟨y, t, l⟩
    exact (key n (y, (t, l.1)) ((mem_threeParts_iff _).2 (Or.inr (Or.inl l.2)))).trans
      (valL n _ l.2)

end Three

/-! ### The induction on the length of the chains -/

namespace coherentExtension

variable {D : Type} [SmallCategory D] {F F' G : D ⥤ SSet.{u}} {K K' : SSet.{u}}

/-- A chain restricted along a simplicial operator. -/
abbrev restrict {m N : ℕ} (σ : ComposableArrows D N) (θ : ⦋m⦌ ⟶ ⦋N⦌) : ComposableArrows D m :=
  θ.toOrderHom.monotone.functor ⋙ σ

/-- A choice of maps for all chains of one length, as in a coherent family. -/
abbrev Choice (F G : D ⥤ SSet.{u}) (K : SSet.{u}) (m : ℕ) : Type u :=
  ∀ σ : ComposableArrows D m, F.obj σ.left ⊗ Δ[m] ⊗ K ⟶ G.obj σ.right

/-- The map chosen for the restriction of a chain, seen on the chain. -/
def push {m N : ℕ} (g : Choice F G K m) (σ : ComposableArrows D N) (θ : ⦋m⦌ ⟶ ⦋N⦌) :
    F.obj σ.left ⊗ Δ[m] ⊗ K ⟶ G.obj σ.right :=
  F.map (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))) ▷ _ ≫ g (restrict σ θ) ≫
    G.map (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last m)))))

/-- Two choices are compatible along a simplicial operator. -/
def Compatible {m N : ℕ} (g : Choice F G K m) (g' : Choice F G K N) (θ : ⦋m⦌ ⟶ ⦋N⦌) : Prop :=
  ∀ σ, F.obj σ.left ◁ (SSet.stdSimplex.map θ ▷ K) ≫ g' σ = push g σ θ

/-- The maps of a coherent family are compatible along every operator. -/
theorem compatible_of_isCoherent {φ : CoherentFamily F G K} (h : φ.IsCoherent) {m N : ℕ}
    (θ : ⦋m⦌ ⟶ ⦋N⦌) : Compatible (φ m) (φ N) θ := fun σ => (h m N θ σ).symm

set_option backward.isDefEq.respectTransparency false in
/-- Restricting a restriction is restricting along the composite. -/
theorem push_push {m M N : ℕ} (g : Choice F G K m) (σ : ComposableArrows D N)
    (θ : ⦋m⦌ ⟶ ⦋M⦌) (η : ⦋M⦌ ⟶ ⦋N⦌) :
    F.map (σ.map (homOfLE (Fin.zero_le (η.toOrderHom 0)))) ▷ _ ≫ push g (restrict σ η) θ ≫
        G.map (σ.map (homOfLE (Fin.le_last (η.toOrderHom (Fin.last M))))) =
      push g σ (θ ≫ η) := by
  rw [push, push, Category.assoc, Category.assoc, ← comp_whiskerRight_assoc, ← F.map_comp,
    ← G.map_comp]
  congr 3
  · exact (σ.map_comp _ _).symm
  · exact (σ.map_comp _ _).symm

set_option backward.isDefEq.respectTransparency false in
/-- The identity restricts nothing. -/
theorem push_id {m : ℕ} (g : Choice F G K m) (σ : ComposableArrows D m) : push g σ (𝟙 _) = g σ := by
  have h₀ : σ.map (homOfLE (Fin.zero_le ((𝟙 ⦋m⦌ : ⦋m⦌ ⟶ ⦋m⦌).toOrderHom 0))) = 𝟙 σ.left :=
    σ.map_id _
  have h₁ : σ.map (homOfLE (Fin.le_last ((𝟙 ⦋m⦌ : ⦋m⦌ ⟶ ⦋m⦌).toOrderHom (Fin.last m)))) =
      𝟙 σ.right := σ.map_id _
  rw [push, h₀, h₁]
  erw [F.map_id, G.map_id, id_whiskerRight, Category.id_comp, Category.comp_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A chain fixed by an idempotent operator sees the same maps through it. -/
theorem push_comp_of_restrict_eq {m N : ℕ} (g : Choice F G K m) {σ : ComposableArrows D N}
    {e : ⦋N⦌ ⟶ ⦋N⦌} (he : restrict σ e = σ) (hee : e ≫ e = e) (θ : ⦋m⦌ ⟶ ⦋N⦌) :
    push g σ (θ ≫ e) = push g σ θ := by
  have hid : ∀ (p q : Fin (N + 1)) (h : p ≤ q), e.toOrderHom p = e.toOrderHom q →
      ∃ w : σ.obj p = σ.obj q, σ.map (homOfLE h) = eqToHom w := fun p q h hpq => by
    have hconst : ∀ (u v : Fin (N + 1)) (huv : u = v) (h' : u ≤ v),
        σ.map (homOfLE h') = eqToHom (congrArg σ.obj huv) := fun u v huv h' => by
      subst huv
      exact σ.map_id u
    refine ⟨(Functor.congr_obj he p).symm.trans ((congrArg σ.obj hpq).trans
      (Functor.congr_obj he q)), (Functor.congr_hom he.symm (homOfLE h)).trans ?_⟩
    refine (congrArg (fun f => eqToHom _ ≫ f ≫ eqToHom _) (hconst _ _ hpq _)).trans ?_
    exact (congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (eqToHom_trans _ _)
  have hp : ∀ p, e.toOrderHom (e.toOrderHom p) = e.toOrderHom p := fun p =>
    congrArg (fun f : (⦋N⦌ : SimplexCategory) ⟶ ⦋N⦌ => f.toOrderHom p) hee
  have key : ∀ (τ : ComposableArrows D N) (hτ : τ = σ) (a : σ.left ⟶ τ.left)
      (b : τ.right ⟶ σ.right), a = eqToHom (by rw [hτ]) → b = eqToHom (by rw [hτ]) →
      F.map a ▷ _ ≫ push g τ θ ≫ G.map b = push g σ θ := by
    rintro τ rfl a b rfl rfl
    simp
  rw [← push_push]
  exact key _ he _ _ (hid _ _ (Fin.zero_le _) (hp 0).symm).choose_spec
    (hid _ _ (Fin.le_last _) (hp _)).choose_spec

/-- Whiskering maps of simplices composes. -/
theorem whisker_map_map {a b c : SimplexCategory} (X : SSet.{u}) (θ : a ⟶ b) (η : b ⟶ c)
    {Z : SSet.{u}} (f : X ⊗ SSet.stdSimplex.obj c ⊗ K ⟶ Z) :
    X ◁ (SSet.stdSimplex.map θ ▷ K) ≫ X ◁ (SSet.stdSimplex.map η ▷ K) ≫ f =
      X ◁ (SSet.stdSimplex.map (θ ≫ η) ▷ K) ≫ f := by
  rw [SSet.stdSimplex.map_comp, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Compatibility passes to restrictions. -/
theorem Compatible.whisker_push {m M N : ℕ} {g : Choice F G K m} {g' : Choice F G K M}
    {θ : ⦋m⦌ ⟶ ⦋M⦌} (h : Compatible g g' θ) (σ : ComposableArrows D N) (η : ⦋M⦌ ⟶ ⦋N⦌) :
    F.obj σ.left ◁ (SSet.stdSimplex.map θ ▷ K) ≫ push g' σ η = push g σ (θ ≫ η) := by
  exact (whisker_exchange_assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (h (restrict σ η))))).trans (push_push g σ θ η))

/-- Compatibility passes to composites. -/
theorem Compatible.comp {m M N : ℕ} {g : Choice F G K m} {g' : Choice F G K M}
    {g'' : Choice F G K N} {θ : ⦋m⦌ ⟶ ⦋M⦌} {η : ⦋M⦌ ⟶ ⦋N⦌} (h : Compatible g g' θ)
    (h' : Compatible g' g'' η) : Compatible g g'' (θ ≫ η) := fun σ => by
  rw [← whisker_map_map, h' σ, h.whisker_push]

/-- A choice is compatible with itself along an identity. -/
theorem Compatible.refl {m : ℕ} (g : Choice F G K m) : Compatible g g (𝟙 _) := fun σ => by
  rw [push_id]
  ext n ⟨x, t, κ⟩
  exact congrArg (fun t' => (g σ).app n (x, (t', κ)))
    (congrArg (fun f : Δ[m] ⟶ Δ[m] => f.app n t) (SSet.stdSimplex.map_id _))

/-- Choices compatible with faces and degeneracies are compatible with all operators. -/
theorem compatible_of_generators {g : ∀ m, Choice F G K m}
    (hδ : ∀ m k, Compatible (g m) (g (m + 1)) (SimplexCategory.δ k))
    (hσ : ∀ m k, Compatible (g (m + 1)) (g m) (SimplexCategory.σ k)) :
    ∀ {m N : ℕ} (θ : ⦋m⦌ ⟶ ⦋N⦌), Compatible (g m) (g N) θ
  | m, N, θ => by
    by_cases hi : Function.Injective θ.toOrderHom
    · by_cases hs : Function.Surjective θ.toOrderHom
      · obtain rfl : m = N := by simpa using Fintype.card_of_bijective ⟨hi, hs⟩
        have := (SimplexCategory.mono_iff_injective (f := θ)).2 hi
        exact SimplexCategory.eq_id_of_mono θ ▸ Compatible.refl _
      · match N, θ with
        | 0, θ => exact absurd (fun x => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩) hs
        | N + 1, θ =>
          obtain ⟨k, θ', rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective θ hs
          exact (compatible_of_generators hδ hσ θ').comp (hδ N k)
    · match m, θ with
      | 0, θ => exact absurd (Function.injective_of_subsingleton (α := Fin 1) _) hi
      | m + 1, θ =>
        obtain ⟨k, θ', rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective θ hi
        exact (hσ m k).comp (compatible_of_generators hδ hσ θ')
  termination_by m N => m + N

/-- A choice restricted along maps of the sources and of the parameters. -/
def pull (α : F' ⟶ F) (κ : K' ⟶ K) {m : ℕ} (g : Choice F G K m) : Choice F' G K' m :=
  fun σ => α.app σ.left ▷ _ ≫ F.obj σ.left ◁ (Δ[m] ◁ κ) ≫ g σ

/-- Restriction along maps of sources and parameters commutes with restriction of chains. -/
theorem push_pull (α : F' ⟶ F) (κ : K' ⟶ K) {m N : ℕ} (g : Choice F G K m)
    (σ : ComposableArrows D N) (θ : ⦋m⦌ ⟶ ⦋N⦌) :
    push (pull α κ g) σ θ =
      α.app σ.left ▷ _ ≫ F.obj σ.left ◁ (Δ[m] ◁ κ) ≫ push g σ θ := by
  ext n ⟨x, t, l⟩
  exact congrArg (fun y => (G.map _).app n ((g (restrict σ θ)).app n (y, (t, κ.app n l))))
    (congrArg (fun f => f.app n x)
      (α.naturality (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))))))

/-- Collapsing the arrow after the vertex `k`. -/
def collapse {m : ℕ} (k : Fin (m + 1)) : (⦋m + 1⦌ : SimplexCategory) ⟶ ⦋m + 1⦌ :=
  SimplexCategory.σ k ≫ SimplexCategory.δ k.succ

/-- A collapse is idempotent. -/
theorem collapse_comp_self {m : ℕ} (k : Fin (m + 1)) : collapse k ≫ collapse k = collapse k := by
  simp only [collapse, Category.assoc]
  rw [SimplexCategory.δ_comp_σ_succ_assoc]

/-- Two collapses commute as seen after the second degeneracy. -/
theorem collapse_collapse_σ {m : ℕ} (k k' : Fin (m + 1)) :
    collapse k ≫ collapse k' ≫ SimplexCategory.σ k =
      collapse k' ≫ collapse k ≫ collapse k' ≫ SimplexCategory.σ k := by
  have hc : ∀ (l : Fin (m + 1)) (x : Fin (m + 2)), ((collapse l).toOrderHom x).val =
      if x.val = l.val + 1 then l.val else x.val := fun l x => by
    show (l.succ.succAbove (l.predAbove x)).val = _
    rcases le_or_gt x l.castSucc with h | h
    · rw [Fin.predAbove_of_le_castSucc l x h, Fin.succAbove_of_castSucc_lt]
      · simp only [Fin.le_def, Fin.val_castSucc, Fin.coe_castPred] at h ⊢
        rw [if_neg (by omega)]
      · simp only [Fin.le_def, Fin.lt_def, Fin.val_castSucc, Fin.coe_castPred, Fin.val_succ] at h ⊢
        omega
    · rw [Fin.predAbove_of_castSucc_lt l x h]
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_pred, Fin.val_succ] at h ⊢
      split_ifs <;> simp only [Fin.val_castSucc, Fin.val_pred, Fin.val_succ] <;> omega
  have hp : ∀ y : Fin (m + 2), (k.predAbove y).val = if y.val ≤ k.val then y.val else y.val - 1 :=
    fun y => by
      rcases le_or_gt y k.castSucc with h | h
      · rw [Fin.predAbove_of_le_castSucc k y h]
        simp only [Fin.le_def, Fin.val_castSucc, Fin.coe_castPred] at h ⊢
        rw [if_pos h]
      · rw [Fin.predAbove_of_castSucc_lt k y h]
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_pred] at h ⊢
        rw [if_neg (by omega)]
  have hs : ∀ y : Fin (m + 2), (SimplexCategory.σ k).toOrderHom y = k.predAbove y := fun _ => rfl
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => Fin.ext ?_))
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, hs]
  by_cases hx : x.val = k'.val + 1
  · rw [hp, hp]
    simp only [hc]
    rw [if_pos hx]
    split_ifs <;> omega
  · rw [show (collapse k').toOrderHom x = x from Fin.ext ((hc k' x).trans (if_neg hx))]

/-- The map forced on a chain that a collapse fixes. -/
def forced {m : ℕ} (g : Choice F G K m) (τ : ComposableArrows D (m + 1)) (k : Fin (m + 1)) :
    F.obj τ.left ⊗ Δ[m + 1] ⊗ K ⟶ G.obj τ.right :=
  F.obj τ.left ◁ (SSet.stdSimplex.map (SimplexCategory.σ k) ▷ K) ≫
    push g τ (SimplexCategory.δ k.succ)

/-- The forced map has the maps of the faces as its faces. -/
theorem forced_faces {m : ℕ} {g : Choice F G K m} (hg : ∀ θ, Compatible g g θ)
    {τ : ComposableArrows D (m + 1)} {k : Fin (m + 1)} (hk : restrict τ (collapse k) = τ)
    (l : Fin (m + 2)) :
    F.obj τ.left ◁ (SSet.stdSimplex.map (SimplexCategory.δ l) ▷ K) ≫ forced g τ k =
      push g τ (SimplexCategory.δ l) := by
  rw [forced, whisker_map_map, (hg _).whisker_push, Category.assoc]
  exact push_comp_of_restrict_eq _ hk (collapse_comp_self k) _

/-- The forced map restricts to the map of a coherent family that the choice restricts to. -/
theorem pull_forced {m : ℕ} (α : F' ⟶ F) (κ : K' ⟶ K) {g : Choice F G K m}
    {φ : CoherentFamily F' G K'} (h : φ.IsCoherent) (hg : pull α κ g = φ m)
    {τ : ComposableArrows D (m + 1)} {k : Fin (m + 1)} (hk : restrict τ (collapse k) = τ) :
    α.app τ.left ▷ _ ≫ F.obj τ.left ◁ (Δ[m + 1] ◁ κ) ≫ forced g τ k = φ (m + 1) τ := by
  have e : α.app τ.left ▷ _ ≫ F.obj τ.left ◁ (Δ[m + 1] ◁ κ) ≫ forced g τ k =
      F'.obj τ.left ◁ (SSet.stdSimplex.map (SimplexCategory.σ k) ▷ K') ≫
        push (pull α κ g) τ (SimplexCategory.δ k.succ) := by
    rw [push_pull]
    rfl
  rw [e, hg, (compatible_of_isCoherent h _).whisker_push]
  exact (congrArg _ (Category.id_comp _).symm).trans
    ((push_comp_of_restrict_eq _ hk (collapse_comp_self k) (𝟙 _)).trans (push_id _ τ))

set_option backward.isDefEq.respectTransparency false in
/-- Forced maps on the fixed chains are compatible with the degeneracies. -/
theorem compatible_σ {m : ℕ} {g : Choice F G K m} (hg : ∀ θ, Compatible g g θ)
    {g' : Choice F G K (m + 1)}
    (hdeg : ∀ τ, (∃ k, restrict τ (collapse k) = τ) →
      ∃ k, restrict τ (collapse k) = τ ∧ g' τ = forced g τ k) (k : Fin (m + 1)) :
    Compatible g' g (SimplexCategory.σ k) := fun ρ => by
  have hδσ : SimplexCategory.δ k.succ ≫ SimplexCategory.σ k = 𝟙 _ :=
    SimplexCategory.δ_comp_σ_succ
  have hk₀ : restrict (restrict ρ (SimplexCategory.σ k)) (collapse k) =
      restrict ρ (SimplexCategory.σ k) := by
    show restrict ρ (collapse k ≫ SimplexCategory.σ k) = _
    rw [collapse, Category.assoc, hδσ, Category.comp_id]
  obtain ⟨k', hk', hv⟩ := hdeg _ ⟨k, hk₀⟩
  let φ : (⦋m⦌ : SimplexCategory) ⟶ ⦋m⦌ :=
    SimplexCategory.δ k.succ ≫ collapse k' ≫ SimplexCategory.σ k
  have hfix : restrict ρ φ = ρ := by
    refine (congrArg (fun τ => restrict τ (SimplexCategory.δ k.succ)) hk').trans ?_
    show restrict ρ (SimplexCategory.δ k.succ ≫ SimplexCategory.σ k) = ρ
    rw [hδσ]
    rfl
  have hc := collapse_collapse_σ k k'
  simp only [collapse, Category.assoc] at hc
  have hφ : φ ≫ φ = φ := by
    simp only [φ, collapse, Category.assoc]
    rw [← hc, SimplexCategory.δ_comp_σ_succ_assoc]
  have key : F.obj ρ.left ◁ (SSet.stdSimplex.map φ ▷ K) ≫ g ρ = g ρ :=
    (hg φ ρ).trans ((congrArg _ (Category.id_comp φ).symm).trans
      ((push_comp_of_restrict_eq _ hfix hφ (𝟙 _)).trans (push_id _ ρ)))
  have e : push g' ρ (SimplexCategory.σ k) =
      F.obj ρ.left ◁ (SSet.stdSimplex.map (SimplexCategory.σ k') ▷ K) ≫
        push g ρ (SimplexCategory.δ k'.succ ≫ SimplexCategory.σ k) := by
    rw [push, hv, forced, Category.assoc, ← push_push]
    exact (whisker_exchange_assoc _ _ _).symm
  rw [e, ← hg _ ρ, ← key, whisker_map_map, whisker_map_map, whisker_map_map]
  refine congrArg (fun f => F.obj ρ.left ◁ (SSet.stdSimplex.map f ▷ K) ≫ g ρ) ?_
  simp only [φ, collapse, Category.assoc]
  exact hc

/-- Precomposition of a simplex of a standard simplex with a simplicial operator, written with
the composition of the simplex category. -/
theorem map_app_objEquiv {a b : SimplexCategory} (θ : a ⟶ b) {n : SimplexCategoryᵒᵖ}
    (y : (SSet.stdSimplex.obj a : SSet.{u}).obj n) :
    SSet.stdSimplex.objEquiv ((SSet.stdSimplex.map θ).app n y) =
      SSet.stdSimplex.objEquiv y ≫ θ := rfl

/-- The maps of two faces of a chain agree on the simplices that lie in both faces. -/
theorem push_face_eq {m : ℕ} {g : Choice F G K m} (hg : ∀ θ, Compatible g g θ)
    (τ : ComposableArrows D (m + 1)) {n : SimplexCategoryᵒᵖ} (x : (F.obj τ.left).obj n)
    (κ : K.obj n) (k k' : Fin (m + 2)) (s s' : (Δ[m] : SSet.{u}).obj n)
    (h : SSet.stdSimplex.objEquiv s ≫ SimplexCategory.δ k =
      SSet.stdSimplex.objEquiv s' ≫ SimplexCategory.δ k') :
    (push g τ (SimplexCategory.δ k)).app n (x, (s, κ)) =
      (push g τ (SimplexCategory.δ k')).app n (x, (s', κ)) := by
  let f := SSet.stdSimplex.objEquiv s
  let r := (Limits.image f).len
  let e : n.unop ⟶ Limits.image f := Limits.factorThruImage f
  let ι : Limits.image f ⟶ ⦋m⦌ := Limits.image.ι f
  have hr : (Limits.image f).len ≤ m := SimplexCategory.len_le_of_mono ι
  have he : Function.Surjective e.toOrderHom := SimplexCategory.epi_iff_surjective.1 inferInstance
  have hfac : e ≫ ι = f := Limits.image.fac f
  obtain ⟨ι', hι'⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' (ι ≫ SimplexCategory.δ k) k'
    fun j hj => by
      obtain ⟨i, rfl⟩ := he j
      refine Fin.succAbove_ne k' ((SSet.stdSimplex.objEquiv s').toOrderHom i) ?_
      refine Eq.trans ?_ hj
      have h' := congrArg (fun φ : n.unop ⟶ ⦋m + 1⦌ => φ.toOrderHom i) h
      refine h'.symm.trans ?_
      exact congrArg (fun φ : n.unop ⟶ ⦋m⦌ => (SimplexCategory.δ k).toOrderHom (φ.toOrderHom i))
        hfac.symm
  have hs' : e ≫ ι' = SSet.stdSimplex.objEquiv s' := by
    rw [← cancel_mono (SimplexCategory.δ k'), Category.assoc, ← hι', ← Category.assoc, hfac]
    exact h
  let ζ : Limits.image f ⟶ ⦋m⦌ := SimplexCategory.Hom.mk
    ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_succ hr)⟩, fun i j hij => hij⟩
  let ρ : (⦋m⦌ : SimplexCategory) ⟶ Limits.image f := SimplexCategory.Hom.mk
    ⟨fun i => ⟨min i.val (Limits.image f).len, Nat.lt_succ_of_le (min_le_right _ _)⟩,
      fun i j hij => Fin.mk_le_mk.2 (min_le_min hij le_rfl)⟩
  have hζρ : ζ ≫ ρ = 𝟙 _ := by
    ext i : 3
    exact Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt))
  let y : (Δ[m] : SSet.{u}).obj n := SSet.stdSimplex.objEquiv.symm (e ≫ ζ)
  have hy : ∀ (t : Limits.image f ⟶ ⦋m⦌) (s₀ : (Δ[m] : SSet.{u}).obj n),
      e ≫ t = SSet.stdSimplex.objEquiv s₀ →
      (SSet.stdSimplex.map (ρ ≫ t)).app n y = s₀ := fun t s₀ ht => by
    apply SSet.stdSimplex.objEquiv.injective
    rw [map_app_objEquiv, Equiv.apply_symm_apply, Category.assoc, reassoc_of% hζρ]
    exact ht
  have hmove : ∀ (j : Fin (m + 2)) (θ : ⦋m⦌ ⟶ ⦋m⦌),
      (push g τ (SimplexCategory.δ j)).app n (x, ((SSet.stdSimplex.map θ).app n y, κ)) =
        (push g τ (θ ≫ SimplexCategory.δ j)).app n (x, (y, κ)) := fun j θ =>
    congrArg (fun φ => φ.app n (x, (y, κ))) ((hg θ).whisker_push τ (SimplexCategory.δ j))
  have hk := hmove k (ρ ≫ ι)
  have hk' := hmove k' (ρ ≫ ι')
  rw [hy ι s hfac] at hk
  rw [hy ι' s' hs'] at hk'
  rw [hk, hk', Category.assoc, Category.assoc, hι']

/-- The maps of the faces of a chain glue on the boundary of its simplex. -/
theorem exists_boundary {m : ℕ} {g : Choice F G K m} (hg : ∀ θ, Compatible g g θ)
    (τ : ComposableArrows D (m + 1)) :
    ∃ b : F.obj τ.left ⊗ (∂Δ[m + 1] : SSet.{u}) ⊗ K ⟶ G.obj τ.right,
      ∀ n (x : (F.obj τ.left).obj n) (t : (∂Δ[m + 1] : SSet.{u}).obj n) (κ : K.obj n)
        (k : Fin (m + 2)) (s : (Δ[m] : SSet.{u}).obj n),
        SSet.stdSimplex.objEquiv s ≫ SimplexCategory.δ k = SSet.stdSimplex.objEquiv t.1 →
        b.app n (x, (t, κ)) = (push g τ (SimplexCategory.δ k)).app n (x, (s, κ)) := by
  classical
  have ex : ∀ n (t : (∂Δ[m + 1] : SSet.{u}).obj n),
      ∃ p : Fin (m + 2) × (n.unop ⟶ ⦋m⦌),
        p.2 ≫ SimplexCategory.δ p.1 = SSet.stdSimplex.objEquiv t.1 := fun n t => by
    obtain ⟨k, θ, h⟩ := SimplexCategory.eq_comp_δ_of_not_surjective
      (SSet.stdSimplex.objEquiv t.1) t.2
    exact ⟨(k, θ), h.symm⟩
  let val : ∀ n, (F.obj τ.left ⊗ (∂Δ[m + 1] : SSet.{u}) ⊗ K).obj n → (G.obj τ.right).obj n :=
    fun n w => (push g τ (SimplexCategory.δ (ex n w.2.1).choose.1)).app n
      (w.1, (SSet.stdSimplex.objEquiv.symm (ex n w.2.1).choose.2, w.2.2))
  have hval : ∀ n (x : (F.obj τ.left).obj n) (t : (∂Δ[m + 1] : SSet.{u}).obj n) (κ : K.obj n)
      (k : Fin (m + 2)) (s : (Δ[m] : SSet.{u}).obj n),
      SSet.stdSimplex.objEquiv s ≫ SimplexCategory.δ k = SSet.stdSimplex.objEquiv t.1 →
      val n (x, (t, κ)) = (push g τ (SimplexCategory.δ k)).app n (x, (s, κ)) :=
    fun n x t κ k s h => push_face_eq hg τ x κ _ _ _ _
      (by rw [Equiv.apply_symm_apply]; exact (ex n t).choose_spec.trans h.symm)
  refine ⟨{ app := fun n => ↾(val n), naturality := fun n n' f => ?_ }, hval⟩
  refine ConcreteCategory.hom_ext _ _ fun ⟨x, t, κ⟩ => ?_
  obtain ⟨⟨k, θ⟩, h⟩ := ex n t
  change val n' ((F.obj τ.left).map f x, ((∂Δ[m + 1] : SSet.{u}).map f t, K.map f κ)) =
    (G.obj τ.right).map f (val n (x, (t, κ)))
  rw [hval n x t κ k (SSet.stdSimplex.objEquiv.symm θ) (by rw [Equiv.apply_symm_apply]; exact h),
    hval n' _ _ _ k ((Δ[m] : SSet.{u}).map f (SSet.stdSimplex.objEquiv.symm θ)) ?_]
  · exact NatTrans.naturality_apply (push g τ (SimplexCategory.δ k)) f
      ((x, (SSet.stdSimplex.objEquiv.symm θ, κ)) : (F.obj τ.left ⊗ Δ[m] ⊗ K).obj n)
  · change (f.unop ≫ SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm θ)) ≫ _ =
      f.unop ≫ SSet.stdSimplex.objEquiv t.1
    rw [Equiv.apply_symm_apply, Category.assoc, h]

variable (L : K.Subcomplex)

/-- A choice restricts to the given family on the smaller source and to the given family on the
smaller parameter object. -/
def Extends (α : F' ⟶ F) (φ : CoherentFamily F' G K) (ψ : CoherentFamily F G (L : SSet.{u}))
    {m : ℕ} (g : Choice F G K m) : Prop :=
  pull α (𝟙 K) g = φ m ∧ pull (𝟙 F) L.ι g = ψ m

variable {L} {α : F' ⟶ F} {φ : CoherentFamily F' G K} {ψ : CoherentFamily F G (L : SSet.{u})}

/-- The value of a choice that restricts to a family, on the smaller source. -/
theorem Extends.app_left {m : ℕ} {g : Choice F G K m} (h : Extends L α φ ψ g)
    (σ : ComposableArrows D m) {n : SimplexCategoryᵒᵖ} (x : (F'.obj σ.left).obj n)
    (t : (Δ[m] : SSet.{u}).obj n) (κ : K.obj n) :
    (g σ).app n ((α.app σ.left).app n x, (t, κ)) = (φ m σ).app n (x, (t, κ)) :=
  congrArg (fun r : Choice F' G K m => (r σ).app n (x, (t, κ))) h.1

/-- The value of a choice that restricts to a family, on the smaller parameter object. -/
theorem Extends.app_right {m : ℕ} {g : Choice F G K m} (h : Extends L α φ ψ g)
    (σ : ComposableArrows D m) {n : SimplexCategoryᵒᵖ} (x : (F.obj σ.left).obj n)
    (t : (Δ[m] : SSet.{u}).obj n) (l : (L : SSet.{u}).obj n) :
    (g σ).app n (x, (t, l.1)) = (ψ m σ).app n (x, (t, l)) :=
  congrArg (fun r : Choice F G (L : SSet.{u}) m => (r σ).app n (x, (t, l))) h.2

/-- Choices for the chains of one length extend to those of the next length. -/
theorem exists_next [∀ d, Mono (α.app d)] (hL : SSet.anodyneExtensions L.ι)
    (hG : ∀ d, SSet.KanComplex (G.obj d)) (hφ : φ.IsCoherent) (hψ : ψ.IsCoherent)
    (hφψ : ψ.precomp α = φ.comap L.ι) {m : ℕ} {g : Choice F G K m} (hg : Extends L α φ ψ g)
    (hg' : ∀ θ, Compatible g g θ) :
    ∃ g' : Choice F G K (m + 1), Extends L α φ ψ g' ∧ (∀ θ, Compatible g' g' θ) ∧
      (∀ k, Compatible g g' (SimplexCategory.δ k)) ∧
      ∀ k, Compatible g' g (SimplexCategory.σ k) := by
  have ext : ∀ τ : ComposableArrows D (m + 1),
      ∃ v : F.obj τ.left ⊗ Δ[m + 1] ⊗ K ⟶ G.obj τ.right,
        (α.app τ.left ▷ _ ≫ F.obj τ.left ◁ (Δ[m + 1] ◁ 𝟙 K) ≫ v = φ (m + 1) τ) ∧
        ((𝟙 F : F ⟶ F).app τ.left ▷ _ ≫ F.obj τ.left ◁ (Δ[m + 1] ◁ L.ι) ≫ v = ψ (m + 1) τ) ∧
        (∀ k, F.obj τ.left ◁ (SSet.stdSimplex.map (SimplexCategory.δ k) ▷ K) ≫ v =
          push g τ (SimplexCategory.δ k)) ∧
        ((∃ k, restrict τ (collapse k) = τ) →
          ∃ k, restrict τ (collapse k) = τ ∧ v = forced g τ k) := fun τ => by
    by_cases hτ : ∃ k, restrict τ (collapse k) = τ
    · obtain ⟨k, hk⟩ := hτ
      exact ⟨forced g τ k, pull_forced α (𝟙 K) hφ hg.1 hk, pull_forced (𝟙 F) L.ι hψ hg.2 hk,
        forced_faces hg' hk, fun _ => ⟨k, hk, rfl⟩⟩
    · obtain ⟨b, hb⟩ := exists_boundary hg' τ
      have := hG τ.right
      have face : ∀ n (t : (∂Δ[m + 1] : SSet.{u}).obj n), ∃ (k : Fin (m + 2))
          (s : (Δ[m] : SSet.{u}).obj n),
          SSet.stdSimplex.objEquiv s ≫ SimplexCategory.δ k = SSet.stdSimplex.objEquiv t.1 ∧
            t.1 = (SSet.stdSimplex.map (SimplexCategory.δ k)).app n s := fun n t => by
        obtain ⟨k, θ, h⟩ := SimplexCategory.eq_comp_δ_of_not_surjective
          (SSet.stdSimplex.objEquiv t.1) t.2
        refine ⟨k, SSet.stdSimplex.objEquiv.symm θ, by rw [Equiv.apply_symm_apply]; exact h.symm,
          SSet.stdSimplex.objEquiv.injective ?_⟩
        rw [map_app_objEquiv, Equiv.apply_symm_apply]
        exact h
      obtain ⟨v, h₁, h₂, h₃⟩ := exists_extension_of_three (i := α.app τ.left)
        (S := (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex)) hL (φ (m + 1) τ) b
        (ψ (m + 1) τ)
        (fun n x t κ => by
          obtain ⟨k, s, hs, ht⟩ := face n t
          rw [hb n _ t κ k s hs, ht]
          refine Eq.trans ?_ (congrArg (fun y => (push g τ (SimplexCategory.δ k)).app n y) rfl)
          refine (congrArg (fun f => f.app n (x, (s, κ)))
            (compatible_of_isCoherent hφ (SimplexCategory.δ k) τ)).trans ?_
          rw [← hg.1, push_pull]
          rfl)
        (fun n x t l => (congrArg (fun r : CoherentFamily F' G (L : SSet.{u}) =>
          (r (m + 1) τ).app n (x, (t, l))) hφψ).symm)
        (fun n x t l => by
          obtain ⟨k, s, hs, ht⟩ := face n t
          rw [hb n _ t l.1 k s hs, ht]
          refine Eq.trans ?_ (congrArg (fun f => f.app n (x, (s, l)))
            (compatible_of_isCoherent hψ (SimplexCategory.δ k) τ)).symm
          rw [← hg.2, push_pull]
          rfl)
      refine ⟨v, ?_, ?_, fun k => ?_, fun h => absurd h hτ⟩
      · rw [← h₁]
        rfl
      · rw [← h₃]
        rfl
      · ext n ⟨x, s, κ⟩
        have hmem : (SSet.stdSimplex.map (SimplexCategory.δ k)).app n s ∈
            (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj n := fun hsurj => by
          obtain ⟨i, hi⟩ := hsurj k
          exact Fin.succAbove_ne k _ hi
        refine (congrArg (fun f => f.app n (x, (⟨_, hmem⟩, κ))) h₂).trans ?_
        exact hb n x ⟨_, hmem⟩ κ k s rfl
  choose g' he₁ he₂ hδ hdeg using ext
  have hσ := compatible_σ hg' hdeg
  refine ⟨g', ⟨funext he₁, funext he₂⟩, fun θ => ?_, fun k τ => hδ τ k, hσ⟩
  by_cases hθ : Function.Injective θ.toOrderHom
  · have := (SimplexCategory.mono_iff_injective (f := θ)).2 hθ
    exact SimplexCategory.eq_id_of_mono θ ▸ Compatible.refl _
  · obtain ⟨k, θ', rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective θ hθ
    obtain ⟨l, θ'', rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective θ' fun h => by
      simpa using Fintype.card_le_of_surjective _ h
    exact (hσ k).comp ((hg' θ'').comp fun τ => hδ τ l)

/-- Choices for the chains of length zero. -/
theorem exists_zero [∀ d, Mono (α.app d)] (hL : SSet.anodyneExtensions L.ι)
    (hG : ∀ d, SSet.KanComplex (G.obj d)) (hφψ : ψ.precomp α = φ.comap L.ι) :
    ∃ g : Choice F G K 0, Extends L α φ ψ g ∧ ∀ θ, Compatible g g θ := by
  have ext : ∀ τ : ComposableArrows D 0, ∃ v : F.obj τ.left ⊗ Δ[0] ⊗ K ⟶ G.obj τ.right,
      (α.app τ.left ▷ _ ≫ F.obj τ.left ◁ (Δ[0] ◁ 𝟙 K) ≫ v = φ 0 τ) ∧
        ((𝟙 F : F ⟶ F).app τ.left ▷ _ ≫ F.obj τ.left ◁ (Δ[0] ◁ L.ι) ≫ v = ψ 0 τ) := fun τ => by
    have := hG τ.right
    let b : F.obj τ.left ⊗ ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⊗ K ⟶ G.obj τ.right :=
      { app := fun n => ↾fun w => isEmptyElim w.2.1
        naturality := fun n n' f => ConcreteCategory.hom_ext _ _ fun w => isEmptyElim w.2.1 }
    obtain ⟨v, h₁, -, h₃⟩ := exists_extension_of_three (i := α.app τ.left)
      (S := (⊥ : (Δ[0] : SSet.{u}).Subcomplex)) hL (φ 0 τ) b (ψ 0 τ)
      (fun n x s κ => isEmptyElim s)
      (fun n x t l => (congrArg (fun r : CoherentFamily F' G (L : SSet.{u}) =>
        (r 0 τ).app n (x, (t, l))) hφψ).symm)
      (fun n x s l => isEmptyElim s)
    exact ⟨v, by rw [← h₁]; rfl, by rw [← h₃]; rfl⟩
  choose g h₁ h₂ using ext
  exact ⟨g, ⟨funext h₁, funext h₂⟩, fun θ =>
    SimplexCategory.isTerminalZero.hom_ext θ (𝟙 _) ▸ Compatible.refl g⟩

end coherentExtension

open coherentExtension in
/-- A coherent family on a subdiagram of the source with all parameters and one on the whole
source with parameters in an anodyne subcomplex, agreeing where both are given, are restrictions
of one coherent family, when the values of the target are Kan complexes. -/
theorem CoherentFamily.exists_extension {D : Type} [SmallCategory D] {F F' G : D ⥤ SSet.{u}}
    {K : SSet.{u}} {α : F' ⟶ F} [∀ d, Mono (α.app d)] {L : K.Subcomplex}
    (hL : SSet.anodyneExtensions L.ι) (hG : ∀ d, SSet.KanComplex (G.obj d))
    {φ : CoherentFamily F' G K} (hφ : φ.IsCoherent)
    {ψ : CoherentFamily F G (L : SSet.{u})} (hψ : ψ.IsCoherent)
    (hφψ : ψ.precomp α = φ.comap L.ι) :
    ∃ χ : CoherentFamily F G K, χ.IsCoherent ∧ χ.precomp α = φ ∧ χ.comap L.ι = ψ := by
  let g : ∀ m, {g : Choice F G K m // Extends L α φ ψ g ∧ ∀ θ, Compatible g g θ} :=
    Nat.rec ⟨(exists_zero hL hG hφψ).choose, (exists_zero hL hG hφψ).choose_spec⟩ fun m g =>
      ⟨(exists_next hL hG hφ hψ hφψ g.2.1 g.2.2).choose,
        (exists_next hL hG hφ hψ hφψ g.2.1 g.2.2).choose_spec.1,
        (exists_next hL hG hφ hψ hφψ g.2.1 g.2.2).choose_spec.2.1⟩
  refine ⟨fun m => (g m).1, fun k n θ σ => ?_, ?_, ?_⟩
  · exact (compatible_of_generators (g := fun m => (g m).1)
      (fun m => (exists_next hL hG hφ hψ hφψ (g m).2.1 (g m).2.2).choose_spec.2.2.1)
      (fun m => (exists_next hL hG hφ hψ hφψ (g m).2.1 (g m).2.2).choose_spec.2.2.2) θ σ).symm
  · funext m σ
    rw [← (g m).2.1.1]
    rfl
  · funext m σ
    rw [← (g m).2.1.2]
    rfl

end HigherCat
