import Canon.Lemmas.InfinityCat.DerivedRectification.Frame
import Canon.Lemmas.InfinityCat.DerivedRectification.SmallHomNerve

/-!
# From first vertices to totalisations

The simplices joined along frames form a homotopy, on the nerve of the category of simplices of
the derived infinity-category, from the first vertices to the rectification read in the derived
infinity-category.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet MonoidalCategory
  CartesianMonoidalCategory CochainComplex.HomComplex

noncomputable section

namespace InfinityCat.DerivedRectification

open DGNerve EnrichedDGCategory

variable {A : Type u} [Category.{v} A] [Abelian A] {n l : ℕ}

namespace Frame

variable (F : Frame A n l) (g : Fin (l + 1) → Bool)

/-- The piece of a chain with one vertex is the identity. -/
theorem piece_self (b : Bool) (i : Fin (l + 1)) (c : Fin 0 → Fin (l + 1)) (h : IsChain i i c) :
    F.piece g b b 0 i i c h = Cochain.ofHom (𝟙 (reindexUp A (F.endpoint b i))) := by
  cases b with
  | false => exact F.base.f_self (F.vertex i) _ _
  | true =>
    refine congrArg Cochain.ofHom ?_
    rw [totalMap_congr (F.simplex i) (F.simplex i) (F.trans_self i h.le)
      (F.simplex_trans i i h.le) rfl, totalMap_id, reindexMap, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]

/-- The piece of a chain with a repetition is zero. -/
theorem piece_eq_zero {m : ℕ} {i j : Fin (l + 1)} {c : Fin (m + 1) → Fin (l + 1)}
    (h : IsChain i j c) (hn : ¬ IsStrictChain i j c) {bi bj : Bool} (hi : g i = bi)
    (hj : g j = bj) : F.piece g bi bj (m + 1) i j c h = 0 := by
  match bi, bj, hi, hj with
  | false, false, _, _ =>
    exact F.base.f_eq_zero m _ _ _ (h.map F.vertex) fun hs =>
      hn (h.isStrictChain_of_map F.vertex hs)
  | true, false, _, _ => rfl
  | true, true, _, _ => rfl
  | false, true, hi, hj =>
    by_cases hall : ∀ t, g (c t) = false
    · rw [F.piece_false_true_eq h hall, mixed_seq_eq_zero F.base (F.op j) (h.map F.vertex)]
      · exact Cochain.zero_comp _ _
      intro hs
      refine hn ⟨lt_of_le_of_ne h.le ?_, fun a b hab => ?_, fun t => ?_, fun t => ?_⟩
      · rintro rfl
        simp [hi] at hj
      · refine F.vertex.monotone.reflect_lt ?_
        have := hs (a + 1) (b + 1) (by omega) (by omega)
        rwa [seq_succ _ _ a.isLt, seq_succ _ _ b.isLt] at this
      · refine F.vertex.monotone.reflect_lt ?_
        have := hs 0 (t + 1) (by omega) (by omega)
        rwa [seq_succ _ _ t.isLt] at this
      · refine lt_of_le_of_ne (h.le_right t) fun he => ?_
        have := hall t
        rw [he, hj] at this
        exact Bool.noConfusion this
    · obtain ⟨r, hr⟩ := not_forall.1 hall
      exact F.piece_false_true_eq_zero h r (by simpa using hr)

/-- The simplex joined along a frame and a monotone choice. -/
def joined (hg : Monotone g) : Simplex ℤ (ChainComplex A ℤ) l where
  obj j := F.endpoint (g j) j
  f m i j c h := F.piece g (g i) (g j) m i j c h
  f_self i c h := F.piece_self g (g i) i c h
  f_eq_zero _ _ _ _ h hn := F.piece_eq_zero g h hn rfl rfl
  d_f_zero i j _ h _ := F.δ_piece_zero h (g i) (g j)
  d_f_succ m _ _ _ h _ := F.δ_piece_succ hg m h rfl rfl

/-- Simplices with the same objects and values are equal. -/
theorem simplex_ext {x y : Simplex ℤ (ChainComplex A ℤ) l} (hobj : x.obj = y.obj)
    (hf : ∀ m i j c h, HEq (x.f m i j c h) (y.f m i j c h)) : x = y :=
  Simplex.ext_of_f hobj (Function.hfunext rfl fun m _ hm => by
    cases hm
    refine Function.hfunext rfl fun i _ hi => ?_
    cases hi
    refine Function.hfunext rfl fun j _ hj => ?_
    cases hj
    refine Function.hfunext rfl fun c _ hc => ?_
    cases hc
    exact Function.hfunext rfl fun h h' _ => hf m i j c h)

/-- A joined simplex restricts as the frame and the choice. -/
theorem joined_map (hg : Monotone g) {l' : ℕ} (α : Fin (l' + 1) →o Fin (l + 1)) :
    (F.joined g hg).map α = (F.restrict α).joined (g ∘ α) (hg.comp α.monotone) := by
  refine simplex_ext rfl fun m i j c h => heq_of_eq ?_
  change F.piece g (g (α i)) (g (α j)) m (α i) (α j) (α ∘ c) (h.map α) =
    (F.restrict α).piece (g ∘ α) (g (α i)) (g (α j)) m i j c h
  generalize g (α i) = bi
  generalize g (α j) = bj
  cases bi <;> cases bj
  · rfl
  · rfl
  · rfl
  · cases m <;> rfl

/-- A frame with a restricted base, on the base. -/
def pushforward {n' : ℕ} (σ : Simplex ℤ (ChainComplex A ℤ) n') (β : Fin (n + 1) →o Fin (n' + 1))
    (h : F.base = σ.map β) : Frame A n' l where
  base := σ
  len := F.len
  simplex := F.simplex
  op j := β.comp (F.op j)
  trans := F.trans
  op_eq i j hij := by rw [F.op_eq i j hij]; rfl
  simplex_eq j := by rw [F.simplex_eq j, h]; rfl
  trans_self := F.trans_self
  trans_comp := F.trans_comp

/-- The joined simplex is that of the frame on the larger base. -/
theorem joined_pushforward {n' : ℕ} (σ : Simplex ℤ (ChainComplex A ℤ) n')
    (β : Fin (n + 1) →o Fin (n' + 1)) (h : F.base = σ.map β) (hg : Monotone g) :
    (F.pushforward σ β h).joined g hg = F.joined g hg := by
  obtain ⟨base, len, simplex, op, trans, op_eq, simplex_eq, trans_self, trans_comp⟩ := F
  obtain rfl : base = σ.map β := h
  have key : ∀ (bi bj : Bool) m i j c hc,
      (pushforward ⟨σ.map β, len, simplex, op, trans, op_eq, simplex_eq, trans_self, trans_comp⟩
        σ β rfl).piece g bi bj m i j c hc =
      (⟨σ.map β, len, simplex, op, trans, op_eq, simplex_eq, trans_self, trans_comp⟩ :
        Frame A n l).piece g bi bj m i j c hc := by
    intro bi bj m i j c hc
    cases bi <;> cases bj
    · rfl
    · simp only [piece]
      split_ifs with hall
      · exact congrArg
          (fun z => Cochain.comp z (Cochain.ofHom _) (add_zero _))
          (mixed_map σ β (op j) (hc.map (Frame.vertex ⟨σ.map β, len, simplex, op, trans, op_eq,
            simplex_eq, trans_self, trans_comp⟩)) le_rfl).symm
      · rfl
    · rfl
    · cases m <;> rfl
  exact simplex_ext rfl fun m i j c hc => heq_of_eq (key _ _ m i j c hc)

end Frame

section Chain

variable {L : SimplexCategoryᵒᵖ}

/-- The frame of a chain of simplices of the derived infinity-category. -/
def chainFrame (c : ComposableArrows (derivedInfinityCategory A).Elements L.unop.len) :
    Frame A (c.obj 0).1.unop.len L.unop.len where
  base := underlyingSimplex (c.obj 0)
  len j := (c.obj j).1.unop.len
  simplex j := underlyingSimplex (c.obj j)
  op j := (c.map (homOfLE (Fin.zero_le j))).1.unop.toOrderHom
  trans _ _ h := (c.map (homOfLE h)).1.unop.toOrderHom
  op_eq _ j h := congrArg (fun f : c.obj 0 ⟶ c.obj j => f.1.unop.toOrderHom)
    (c.map_comp (homOfLE (Fin.zero_le _)) (homOfLE h))
  simplex_eq j := (congrArg Subtype.val (c.map (homOfLE (Fin.zero_le j))).2).symm
  trans_self i _ := congrArg (fun f : c.obj i ⟶ c.obj i => f.1.unop.toOrderHom) (c.map_id i)
  trans_comp i _ k h h' := congrArg (fun f : c.obj i ⟶ c.obj k => f.1.unop.toOrderHom)
    (c.map_comp (homOfLE h) (homOfLE h'))

/-- The choice of a simplex of the interval. -/
def choice (x : (Δ[1] : SSet.{w}).obj L) : Fin (L.unop.len + 1) → Bool :=
  fun i => decide ((stdSimplex.objEquiv.{w} x).toOrderHom i = 1)

/-- The choice of a simplex of the interval is monotone. -/
theorem monotone_choice (x : (Δ[1] : SSet.{w}).obj L) : Monotone (choice x) := by
  intro i j h
  have := (stdSimplex.objEquiv.{w} x).toOrderHom.monotone h
  unfold choice
  revert this
  generalize (stdSimplex.objEquiv.{w} x).toOrderHom i = a
  generalize (stdSimplex.objEquiv.{w} x).toOrderHom j = b
  revert a b
  decide

/-- A joined simplex along a chain lies in the derived infinity-category. -/
theorem joined_mem (c : ComposableArrows (derivedInfinityCategory A).Elements L.unop.len)
    (g : Fin (L.unop.len + 1) → Bool) (hg : Monotone g) :
    (chainFrame c).joined g hg ∈
      (fullSubcomplex (dgNerve ℤ (ChainComplex A ℤ)) {x | IsFibrantComplex A (x.obj 0)}).obj L := by
  intro w
  have key : ∀ (b : Bool) j, IsFibrantComplex A ((chainFrame c).endpoint b j) := by
    intro b j
    cases b
    · exact isFibrantComplex_obj (c.obj 0) ((chainFrame c).vertex j)
    · exact isFibrantComplex_totalChain _ (isFibrantComplex_obj (c.obj j))
  exact key (g (w.toOrderHom 0)) (w.toOrderHom 0)

variable (A) in
/-- The homotopy from the first vertex map to the rectification. -/
def comparison :
    nerve (derivedInfinityCategory A).Elements ⊗ Δ[1] ⟶ derivedInfinityCategory A where
  app L := ↾fun p => ⟨(chainFrame p.1).joined (choice p.2) (monotone_choice p.2),
    joined_mem p.1 (choice p.2) (monotone_choice p.2)⟩
  naturality L L' φ := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    obtain ⟨c, x⟩ := p
    refine Subtype.ext ?_
    let α := φ.unop.toOrderHom
    let c' : ComposableArrows (derivedInfinityCategory A).Elements L'.unop.len :=
      c.whiskerLeft α.monotone.functor
    change (chainFrame c').joined (choice x ∘ α) ((monotone_choice x).comp α.monotone) =
      ((chainFrame c).joined (choice x) (monotone_choice x)).map α
    rw [Frame.joined_map, ← Frame.joined_pushforward (chainFrame c') _ (chainFrame c).base
      ((chainFrame c).op (α 0)) ((chainFrame c).simplex_eq (α 0))]
    congr 1
    unfold Frame.pushforward Frame.restrict
    congr 1
    funext j
    exact ((chainFrame c).op_eq (α 0) (α j) (α.monotone (Fin.zero_le j))).symm

/-- The homotopy ends at the rectification. -/
theorem ι₁_comparison :
    ι₁ ≫ comparison A = nerveMapOfSmallHom (rectification A) ≫ derivedOfFibrant A :=
  SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun c => by
    refine Subtype.ext (Frame.simplex_ext ?_ ?_)
    · funext j
      rfl
    · intro m i j d h
      cases m <;> exact HEq.rfl

end Chain

end InfinityCat.DerivedRectification
