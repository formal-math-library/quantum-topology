import Canon.Lemmas.FurtherProofs.EmergentFermions.Bosonic.Family

/-!
# Every supercohomology class is that of a family

For a finite supergroup `(G, 1)`, a map of superspaces up to coherent homotopy from `BG` gives a
family of supercohomology cocycles over `G`, and a homotopy gives a family over `G × {0, 1}`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherFusion HigherCat StatementNotions
  Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions.Family

variable {S : FiniteSupergroup.{0}} (hS : S.parity = 1)

/-- A simplex of the product of the classifying space with the universal space. -/
noncomputable def cellOver {n : ℕ} (γ : Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (v : Fin (n + 1) → S.carrier) :
    (homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ (classifyingSuperspace S).X) _⦋n⦌ :=
  (fun i => word (γ i), groupSimplex v)

theorem cellOver_mul {n : ℕ} (γ : Fin (n + 1) → Fin (n + 1) → ZMod 2) (v : Fin (n + 1) → S.carrier)
    (g : S.carrier) : cellOver γ (fun i => v i * g) = cellOver γ v :=
  Prod.ext rfl (groupSimplex_mul v g)

include hS in
theorem cellOver_translate {n : ℕ} (p : Fin (n + 1) → ZMod 2)
    (γ : Fin (n + 1) → Fin (n + 1) → ZMod 2) (v : Fin (n + 1) → S.carrier) :
    cellOver (fun i j => γ i j + (p i + p j)) v =
      (fun i => mulApp BZTwo.X (word p) ((cellOver γ v).1 i),
        smulApp BZTwo.X (classifyingSuperspace S).X (word p) (cellOver γ v).2) := by
  refine Prod.ext (funext fun i => ?_) ?_
  · refine Eq.trans (word_eq fun a b => ?_) (mulApp_word p (γ i)).symm
    simp only [Pi.add_apply]
    ring
  · refine Eq.trans ?_ (smulApp_groupSimplex (θ := parityInvolution S) (ε := S.parity) rfl p v).symm
    simp only [hS, ite_self, one_mul]
    rfl

theorem cellOver_universalParity {n : ℕ}
    (p : (homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ (classifyingSuperspace S).X) _⦋n⦌) :
    cellOver (universalParity p.1) (vertexElement (θ := parityInvolution S) p.2) = p := by
  refine Prod.ext (funext fun i => ?_) (groupSimplex_vertexElement (θ := parityInvolution S) p.2)
  refine Eq.trans (word_eq fun a b => ?_) (word_potential (p.1 i))
  exact add_sub_add_left_eq_sub _ _ _

/-! ### Maps -/

variable (f : (Superspace.mapSpace (classifyingSuperspace S) supercohomologySpace) _⦋0⦌)

/-- The cocycles of a map. -/
noncomputable def mapFamily {ι : Type} (γ : ι → ι → ZMod 2) (v : ι → S.carrier) :
    MonotoneFamily ι where
  val w := value f (cellOver (fun i j => γ (w i) (w j)) (v ∘ w))
  val_comp {m n} w φ hφ := value_map f (SimplexCategory.mkHom ⟨φ, hφ⟩ : ⦋m⦌ ⟶ ⦋n⦌).op
    (cellOver (fun i j => γ (w i) (w j)) (v ∘ w))

include hS in
theorem mapFamily_translate {ι : Type} (p : ι → ZMod 2) (γ : ι → ι → ZMod 2) (v : ι → S.carrier)
    {n : ℕ} (w : Fin (n + 1) → ι) : (mapFamily f (fun i j => γ i j + (p i + p j)) v).val w =
      translate (p ∘ w) ((mapFamily f γ v).val w) := by
  refine (congrArg (value f) (cellOver_translate hS (p ∘ w) (fun i j => γ (w i) (w j))
    (v ∘ w))).trans ((f.2 (op ⦋n⦌) (⦋n⦌.const ⦋0⦌ 0).op (word (p ∘ w))
      (cellOver (fun i j => γ (w i) (w j)) (v ∘ w))).trans ?_)
  have h (u v w : ZMod 2) : u - w + (v - w) = u + v := by
    revert u v w
    decide
  refine Supersimplex.ext (funext fun i => funext fun j => ?_) rfl rfl rfl
  exact congrArg (((mapFamily f γ v).val w).parity i j + ·) (h (p (w i)) (p (w j)) (p (w 0)))

/-- The family of a map. -/
noncomputable def ofMap : Family S.carrier where
  val γ v := withParity γ.val (mapFamily f γ.val v).cocycle
  parity_eq _ _ := parity_withParity _ _
  val_comp φ γ v := congrArg (withParity _) ((mapFamily f γ.val v).cocycle_comap φ)
  val_shift p γ v := (congrArg (withParity _) (MonotoneFamily.cocycle_translate fun w =>
    mapFamily_translate hS f p γ.val v w)).trans (withParity_translate _ _ _)

theorem isInvariant_ofMap : (ofMap hS f).IsInvariant := fun g => by
  refine Family.ext ?_
  funext ι γ v
  exact congrArg (withParity γ.val) (MonotoneFamily.cocycle_congr fun w =>
    congrArg (value f) (cellOver_mul _ (v ∘ w) g))

/-- Every map is homotopic to that of its family. -/
theorem cls_ofMap : cls hS (isInvariant_ofMap hS f) = SSet.π₀.mk f := by
  let v {n : SimplexCategoryᵒᵖ} (σ : (classifyingSuperspace S).X.obj n) :=
    vertexElement (θ := parityInvolution S) σ
  let H {n : ℕ} (γ : Fin (n + 1) → Fin (n + 1) → ZMod 2) (v : Fin (n + 1) → S.carrier)
      (w : Fin (n + 1) → Fin 2) :=
    withParity (partSymmetrise γ w) ((mapFamily f (partSymmetrise γ w) v).homotopy id w)
  have hH {n : ℕ} (γ : Fin (n + 1) → Fin (n + 1) → ZMod 2) (v : Fin (n + 1) → S.carrier)
      (w : Fin (n + 1) → Fin 2) (g : S.carrier) : H γ (fun i => v i * g) w = H γ v w := by
    refine congrArg (withParity _) ?_
    refine ((mapFamily f (partSymmetrise γ w) v).homotopy_translate (p := fun _ => 0) (v := id)
      (v' := id) (fun a => ?_) w).trans (translate_zero _)
    exact (congrArg (value f) (cellOver_mul _ (v ∘ a) g)).trans (translate_zero _).symm
  let e : (Superspace.mapSpace (classifyingSuperspace S) supercohomologySpace) _⦋1⦌ :=
    ⟨{ app := fun c b => ↾fun p => H (universalParity p.1) (v p.2) b.unop.toOrderHom
       naturality := fun {c d} θ b => by
        ext p
        refine Eq.trans (congrArg (H _ · _)
          (funext (vertexElement_map (θ := parityInvolution S) θ p.2))) ((hH _ _ _ _).trans ?_)
        have hγ : partSymmetrise (universalParity ((homotopyFixedPoints.universalSpace
            BZTwo.{0}.X ⊗ (classifyingSuperspace S).X).map θ p).1)
              (b.unop.toOrderHom ∘ θ.unop.toOrderHom) = fun i j =>
            partSymmetrise (universalParity p.1) b.unop.toOrderHom (θ.unop.toOrderHom i)
              (θ.unop.toOrderHom j) := by
          funext i j
          refine Eq.trans ?_ (partSymmetrise_comp (universalParity p.1) _
            θ.unop.toOrderHom.monotone i j)
          exact congrArg (partSymmetrise · _ i j) (funext fun i => funext fun j =>
            universalParity_map θ p.1 i j)
        refine (congrArg (fun γ => withParity γ ((mapFamily f γ _).homotopy id
          (b.unop.toOrderHom ∘ θ.unop.toOrderHom))) hγ).trans ?_
        have h := congrArg (withParity fun i j => partSymmetrise (universalParity p.1)
          b.unop.toOrderHom (θ.unop.toOrderHom i) (θ.unop.toOrderHom j))
          ((mapFamily f (partSymmetrise (universalParity p.1) b.unop.toOrderHom)
            (v p.2)).homotopy_comp id b.unop.toOrderHom θ.unop.toOrderHom.monotone)
        exact h },
      fun c b z p => by
        have hγ : partSymmetrise (universalParity fun k => mulApp BZTwo.X z (p.1 k))
            b.unop.toOrderHom = fun i j => partSymmetrise (universalParity p.1)
              b.unop.toOrderHom i j + (potential z i + potential z j) := by
          funext i j
          refine Eq.trans ?_ (partSymmetrise_add (universalParity p.1) _ (potential z) i j)
          exact congrArg (partSymmetrise · _ i j) (funext fun i => funext fun j =>
            universalParity_mul z p.1 i j)
        refine (congrArg (H _ · _) (funext (vertexElement_smul_eq hS z p.2))).trans ?_
        refine (congrArg (fun γ => withParity γ ((mapFamily f γ (v p.2)).homotopy id
          b.unop.toOrderHom)) hγ).trans ?_
        exact (congrArg (withParity _) ((mapFamily f _ (v p.2)).homotopy_translate
          (fun a => mapFamily_translate hS f (potential z) _ _ a) _)).trans
            (withParity_translate _ _ _)⟩
  rw [← mk_matched (zeroMap (classifyingSuperspace S)) f]
  symm
  refine SSet.π₀.sound ⟨e, ?_, ?_⟩
  · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext p
    refine (congrArg (H (universalParity p.1) (v p.2)) (a₂ := 0) (funext fun i =>
      congrArg (Fin.succAbove (1 : Fin 2)) (Subsingleton.elim (α := Fin 1) _ 0))).trans ?_
    refine (congrArg (fun γ => withParity γ ((mapFamily f γ (v p.2)).homotopy id 0))
      (partSymmetrise_zero (universalParity p.1))).trans (congrArg (withParity _) ?_)
    refine (MonotoneFamily.homotopy_zero _ id).trans ?_
    exact (congrArg (value f) (cellOver_universalParity p)).trans (app_eq_value f b p).symm
  · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext p
    refine (congrArg (H (universalParity p.1) (v p.2)) (a₂ := 1) (funext fun i =>
      congrArg (Fin.succAbove (0 : Fin 2)) (Subsingleton.elim (α := Fin 1) _ 0))).trans ?_
    refine (congrArg (fun γ => withParity γ ((mapFamily f γ (v p.2)).homotopy id 1))
      (partSymmetrise_one (universalParity p.1))).trans (congrArg (withParity _) ?_)
    exact MonotoneFamily.homotopy_one _ id

/-- The value of the map of a family on a simplex. -/
theorem value_map_cellOver {Φ : Family S.carrier} (hΦ : Φ.IsInvariant) {n : ℕ}
    (γ : Pairing (Fin (n + 1))) (v : Fin (n + 1) → S.carrier) :
    value (map hS hΦ) (cellOver γ.val v) = Φ.val γ v := by
  refine Eq.trans ?_ (hΦ.val_mul γ v (v 0)⁻¹)
  refine congrArg (Φ.val · _) (Pairing.ext (funext fun i => funext fun j => ?_))
  have h2 (i j : Fin (n + 1)) : universalParity (cellOver γ.val v).1 i j = γ.val i j := by
    have h3 (a b c : ZMod 2) : a - c + (b - c) = a + b := by
      revert a b c
      decide
    exact (h3 _ _ _).trans ((congrArg (· + γ.val i j) (γ.self i)).trans (zero_add _))
  change symmetrise (universalParity (cellOver γ.val v).1) i j = γ.val i j
  unfold symmetrise
  rcases le_total i j with h3 | h3
  · rw [min_eq_left h3, max_eq_right h3, h2]
  · rw [min_eq_right h3, max_eq_left h3, h2, γ.symm]

theorem cocycle_mapFamily_map {Φ : Family S.carrier} (hΦ : Φ.IsInvariant) {ι : Type}
    (γ : Pairing ι) (v : ι → S.carrier) :
    (mapFamily (map hS hΦ) γ.val v).cocycle = Φ.val γ v :=
  (MonotoneFamily.cocycle_congr (R' := .ofCocycle (Φ.val γ v)) fun w =>
    (value_map_cellOver hS hΦ (γ.comp w) _).trans (Φ.val_comp w γ v)).trans
      (MonotoneFamily.cocycle_ofCocycle _)

/-! ### Homotopies -/

section Edge

variable (u : (Superspace.mapSpace (classifyingSuperspace S) supercohomologySpace) _⦋1⦌)

/-- The cocycles of a homotopy. -/
noncomputable def edgeFamily {ι : Type} (γ : ι → ι → ZMod 2) (v : ι → S.carrier) :
    EdgeFamily ι where
  val {n} w b := u.1.app (op ⦋n⦌) (SimplexCategory.mkHom b : ⦋n⦌ ⟶ ⦋1⦌).op
    (cellOver (fun i j => γ (w i) (w j)) (v ∘ w))
  val_comp {m n} w b φ := ihom_app_map u.1 (SimplexCategory.mkHom b : ⦋n⦌ ⟶ ⦋1⦌).op
    (SimplexCategory.mkHom φ : ⦋m⦌ ⟶ ⦋n⦌).op (cellOver (fun i j => γ (w i) (w j)) (v ∘ w))

theorem cocycle_edgeFamily_comp {ι κ : Type} (φ : κ → ι) (γ : ι → ι → ZMod 2)
    (v : ι → S.carrier) : (edgeFamily u (fun i j => γ (φ i) (φ j)) (v ∘ φ)).cocycle =
      pullback (fun w => (φ w.1, w.2)) (edgeFamily u γ v).cocycle :=
  (edgeFamily u γ v).family.cocycle_comap fun w : κ × Fin 2 => (φ w.1, w.2)

theorem cocycle_edgeFamily_mul {ι : Type} (γ : ι → ι → ZMod 2) (v : ι → S.carrier)
    (g : S.carrier) : (edgeFamily u γ fun i => v i * g).cocycle = (edgeFamily u γ v).cocycle := by
  refine MonotoneFamily.cocycle_congr fun {n} w => ?_
  exact congrArg (fun σ => pullback (MonotoneFamily.place (fun i => (w i).2) id)
    (u.1.app _ (SimplexCategory.mkHom (EdgeFamily.half n) : ⦋n + 1 + n⦌ ⟶ ⦋1⦌).op σ))
      (cellOver_mul _ (v ∘ MonotoneFamily.extend (fun i => (w i).1) id) g)

include hS in
theorem cocycle_edgeFamily_translate {ι : Type} (p : ι → ZMod 2) (γ : ι → ι → ZMod 2)
    (v : ι → S.carrier) : (edgeFamily u (fun i j => γ i j + (p i + p j)) v).cocycle =
      translate (fun w => p w.1) (edgeFamily u γ v).cocycle := by
  refine MonotoneFamily.cocycle_translate fun {n} w => ?_
  let a := MonotoneFamily.extend (fun i => (w i).1) id
  have h0 (u v w : ZMod 2) : u - w + (v - w) = u + v := by
    revert u v w
    decide
  have h : (edgeFamily u (fun i j => γ i j + (p i + p j)) v).val a (EdgeFamily.half n) =
      translate (p ∘ a) ((edgeFamily u γ v).val a (EdgeFamily.half n)) := by
    refine (congrArg (u.1.app _ _) (cellOver_translate hS (p ∘ a) (fun i j => γ (a i) (a j))
      (v ∘ a))).trans ((u.2 _ _ (word (p ∘ a)) (cellOver (fun i j => γ (a i) (a j))
        (v ∘ a))).trans ?_)
    refine Supersimplex.ext (funext fun i => funext fun j => ?_) rfl rfl rfl
    exact congrArg (((edgeFamily u γ v).val a (EdgeFamily.half n)).parity i j + ·)
      (h0 (p (a i)) (p (a j)) (p (a 0)))
  refine (congrArg (pullback (MonotoneFamily.place (fun i => (w i).2) id)) h).trans ?_
  refine congrArg (fun q => translate q (pullback (MonotoneFamily.place (fun i => (w i).2) id)
    ((edgeFamily u γ v).val a (EdgeFamily.half n)))) (funext fun i => congrArg p ?_)
  unfold MonotoneFamily.place
  split_ifs
  exacts [MonotoneFamily.extend_left (fun i => (w i).1) id i,
    MonotoneFamily.extend_right (fun i => (w i).1) id i]

/-- The family of a homotopy. -/
noncomputable def ofEdge : Family (S.carrier × Fin 2) where
  val γ v := withParity γ.val (pullback (fun i => (i, (v i).2))
    (edgeFamily u γ.val fun i => (v i).1).cocycle)
  parity_eq _ _ := parity_withParity _ _
  val_comp φ γ v := by
    have h := congrArg (fun x => withParity (γ.comp φ).val
      (pullback (fun i => (i, (v (φ i)).2)) x)) (cocycle_edgeFamily_comp u φ γ.val fun i => (v i).1)
    exact h
  val_shift p γ v := (congrArg (fun x => withParity _ (pullback (fun i => (i, (v i).2)) x))
    (cocycle_edgeFamily_translate hS u p γ.val fun i => (v i).1)).trans (withParity_translate γ.val
      p (pullback (fun i => (i, (v i).2)) (edgeFamily u γ.val fun i => (v i).1).cocycle))

theorem comap_ofEdge (g : S.carrier) :
    (ofEdge hS u).comap (fun v => (v.1 * g, v.2)) = ofEdge hS u := by
  refine Family.ext ?_
  funext ι γ v
  exact congrArg (fun x => withParity γ.val (pullback (fun i => (i, (v i).2)) x))
    (cocycle_edgeFamily_mul u γ.val (fun i => (v i).1) g)

theorem cocycle_atEnd (j : Fin 2)
    {f : (Superspace.mapSpace (classifyingSuperspace S) supercohomologySpace) _⦋0⦌}
    (h : (Superspace.mapSpace (classifyingSuperspace S) supercohomologySpace).δ j.rev u = f)
    {ι : Type} (γ : ι → ι → ZMod 2) (v : ι → S.carrier) :
    ((edgeFamily u γ v).atEnd j).cocycle = (mapFamily f γ v).cocycle := by
  subst h
  refine MonotoneFamily.cocycle_congr fun {n} w => ?_
  have h1 : (SimplexCategory.mkHom (OrderHom.const _ j) : ⦋n⦌ ⟶ ⦋1⦌) =
      ⦋n⦌.const ⦋0⦌ 0 ≫ SimplexCategory.δ j.rev := hom_eq fun i => by
    have h : ∀ j k : Fin 2, k = j.rev → j = k.succAbove (0 : Fin 1) := by decide
    exact h j _ rfl
  exact congrArg (fun b => u.1.app (op ⦋n⦌) b.op (cellOver (fun i j => γ (w i) (w j)) (v ∘ w))) h1

end Edge

/-- Families with the same class are joined by an invariant family over `G × {0, 1}`. -/
theorem exists_of_cls_eq {Φ Ψ : Family S.carrier} (hΦ : Φ.IsInvariant) (hΨ : Ψ.IsInvariant)
    (h : cls hS hΦ = cls hS hΨ) : ∃ X : Family (S.carrier × Fin 2),
      (∀ g, X.comap (fun v => (v.1 * g, v.2)) = X) ∧ X.comap (·, 0) = Φ ∧ X.comap (·, 1) = Ψ := by
  have := FurtherProofs.kanComplex_mapSpace (classifyingSuperspace S) (Y := supercohomologySpace)
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ h
  have h1 {Φ : Family S.carrier} (hΦ : Φ.IsInvariant) (j : Fin 2)
      (h : (Superspace.mapSpace (classifyingSuperspace S) supercohomologySpace).δ j.rev e.edge =
        map hS hΦ) : (ofEdge hS e.edge).comap (·, j) = Φ := by
    refine Family.ext ?_
    funext ι γ v
    refine (congrArg (withParity γ.val) (((edgeFamily e.edge γ.val v).pullback_cocycle j).trans
      ((cocycle_atEnd e.edge j h γ.val v).trans (cocycle_mapFamily_map hS hΦ γ v)))).trans ?_
    exact (congrArg (withParity · _) (Φ.parity_eq γ v).symm).trans (withParity_parity _)
  exact ⟨ofEdge hS e.edge, comap_ofEdge hS e.edge, h1 hΦ 0 e.src_eq, h1 hΨ 1 e.tgt_eq⟩

end FurtherProofs.EmergentFermions.Family
