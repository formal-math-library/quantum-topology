import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic
import Canon.Lemmas.FoundationalLemmas.MaxOrder.SymmetricMonoidal
import Canon.Lemmas.FoundationalLemmas.UnderlyingRetraction
import Canon.Lemmas.InfinityCat.SectionLocalization
import Canon.Lemmas.SSet.FunctorComplexHo

/-!
# The inequalities of natural numbers with equal supports

For the class `W` of the inequalities `a ≤ b` of natural numbers with `a = 0` exactly when `b = 0`
in the symmetric monoidal category `(ℕ, ≤, max)`: the map to the truth values that remembers the
supports, its section, and the membership in `W^⊗`. Nothing here uses a localization.

## Main results

* `FoundationalLemmas.MaxOrder.SameSupport`, `supportMap`, and the class `Rises` of the strict
  inequality of truth values.
* `FoundationalLemmas.MaxOrder.isTensorWeakEquivalence_idHom_iff`: an inequality of families over
  `id_⟨n⟩` lies in `W^⊗` exactly when each of its `n` components lies in `W`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet Simplicial Opposite

noncomputable section

namespace FoundationalLemmas.MaxOrder

variable {M : Type} [SemilatticeSup M] [OrderBot M]

omit [OrderBot M] in
/-- The morphism over `id_⟨n⟩` from a family to a larger one. -/
def idHom {n : ℕ} {a b : Fin n → M} (h : a ≤ b) :
    (⟨FinPointed.of n, a⟩ : Family M) ⟶ ⟨FinPointed.of n, b⟩ :=
  ⟨𝟙 _, fun i _ hij => (h i).trans_eq (congrArg b (Option.some_injective _ hij))⟩

omit [OrderBot M] in
/-- An edge of families over an identity is determined by its end points. -/
theorem eq_edge_idHom {n : ℕ} {a b : Fin n → M} (h : a ≤ b) {e : (total M) _⦋1⦌}
    (h0 : e.down.obj 0 = ⟨FinPointed.of n, a⟩) (h1 : e.down.obj 1 = ⟨FinPointed.of n, b⟩)
    (he : (proj M).app _ e = finStarEdge (𝟙 (FinPointed.of n))) : e = edge (idHom h) := by
  obtain ⟨a', b', f, hf, rfl⟩ := exists_edge_eq _ e he
  obtain rfl : a' = a := eq_of_heq (Family.mk.inj h0).2
  obtain rfl : b' = b := eq_of_heq (Family.mk.inj h1).2
  rw [show f = idHom h from Subtype.ext hf]

/-- The functor from families of natural numbers to families of truth values: whether each member
is positive. -/
def support : Family ℕ ⥤ Family Bool where
  obj x := ⟨x.card, fun i => decide (0 < x.val i)⟩
  map f := ⟨f.1, fun i j h => Bool.le_iff_imp.2 fun hi =>
    decide_eq_true ((of_decide_eq_true hi).trans_le (f.2 i j h))⟩

/-- The functor from families of truth values to families of natural numbers `0` and `1`. -/
def indicator : Family Bool ⥤ Family ℕ where
  obj x := ⟨x.card, fun i => (x.val i).toNat⟩
  map f := ⟨f.1, fun i j h => Bool.toNat_le_toNat (f.2 i j h)⟩

/-- The indicators of the supports are below the members. -/
def indicatorLE : support ⋙ indicator ⟶ 𝟭 (Family ℕ) where
  app x := ⟨𝟙 _, fun i j h => by
    obtain rfl : i = j := Option.some_injective _ h
    change (decide (0 < x.val i)).toNat ≤ x.val i
    by_cases hi : 0 < x.val i <;> simp [hi]; omega⟩
  naturality _ _ f := Subtype.ext
    ((Category.comp_id f.1).trans (Category.id_comp f.1).symm)

/-- The map of nerves of the support functor. -/
def supportMap : total ℕ ⟶ total Bool := uliftFunctor.{0}.map (nerveMap support)

/-- The map of nerves of the indicator functor. -/
def indicatorMap : total Bool ⟶ total ℕ := uliftFunctor.{0}.map (nerveMap indicator)

/-- The support lies over `N(Fin∗)`. -/
theorem supportMap_proj : supportMap ≫ proj Bool = proj ℕ := by
  ext k σ
  rfl

/-- The support of an indicator is the given family. -/
theorem indicatorMap_supportMap : indicatorMap ≫ supportMap = 𝟙 (total Bool) := by
  have h : indicator ⋙ support = 𝟭 (Family Bool) := by
    refine CategoryTheory.Functor.hext (fun x => ?_) fun x y f => ?_
    · exact congrArg (Family.mk _) (funext fun i => by
        change decide (0 < (x.val i).toNat) = x.val i
        cases x.val i <;> rfl)
    · have hobj : ∀ z : Family Bool, (indicator ⋙ support).obj z = z := fun z =>
        congrArg (Family.mk _) (funext fun i => by
          change decide (0 < (z.val i).toNat) = z.val i
          cases z.val i <;> rfl)
      exact Subtype.heq_iff_coe_heq (by rw [hobj x, hobj y]; rfl)
        (by rw [hobj x, hobj y]; exact HEq.rfl) |>.2 HEq.rfl
  ext k σ
  refine ULift.ext _ _ ?_
  change σ.down ⋙ (indicator ⋙ support) = σ.down
  rw [h]
  rfl

/-- The class `W`: an edge of the underlying ∞-category of `(ℕ, ≤, max)` whose end points are both
zero or both positive. -/
def SameSupport (w : (underlyingCategory (proj ℕ)) _⦋1⦌) : Prop :=
  ∀ i j, (0 < (((underlyingι (proj ℕ)).app _ w).down.obj 0).val i ↔
    0 < (((underlyingι (proj ℕ)).app _ w).down.obj 1).val j)

/-- The class of the strict inequality `false ≤ true`. -/
def Rises (w : (underlyingCategory (proj Bool)) _⦋1⦌) : Prop :=
  (∀ i, (((underlyingι (proj Bool)).app _ w).down.obj 0).val i = false) ∧
    ∀ j, (((underlyingι (proj Bool)).app _ w).down.obj 1).val j = true

omit [OrderBot M] in
/-- An inequality of one-member families is an edge of the underlying simplicial set. -/
theorem exists_underlyingι_eq_idHom {a b : Fin 1 → M} (h : a ≤ b) :
    ∃ w, (underlyingι (proj M)).app _ w = edge (idHom h) := by
  have hg : SSet.yonedaEquiv.symm (edge (idHom h)) ≫ proj M =
      stdSimplex.isTerminalObj₀.from _ ≫ const (finStarVertex 1) := by
    rw [comp_const]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact (proj_edge _).trans (ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl)))
  refine ⟨SSet.yonedaEquiv (pullback.lift _ _ hg), ?_⟩
  rw [← SSet.yonedaEquiv_comp]
  exact (congrArg SSet.yonedaEquiv (pullback.lift_fst _ _ _)).trans (Equiv.apply_symm_apply _ _)

/-- An inequality of families whose members are the inequalities of edges in `W` lies in
`W^⊗`. -/
theorem isTensorWeakEquivalence_idHom_of_members
    {W : (underlyingCategory (proj M)) _⦋1⦌ → Prop} {n : ℕ} {a b : Fin n → M} (h : a ≤ b)
    (hall : ∀ i, ∃ w, W w ∧ (underlyingι (proj M)).app _ w =
      edge (idHom (show (fun _ : Fin 1 => a i) ≤ fun _ => b i from fun _ => h i))) :
    IsTensorWeakEquivalence (proj M) W (edge (idHom h)) := by
  refine ⟨n, proj_edge _, fun i => ?_⟩
  obtain ⟨w, hw, hwe⟩ := hall i
  let g := idHom (show (fun _ : Fin 1 => a i) ≤ fun _ => b i from fun _ => h i)
  let toMember (v : Fin n → M) :
      (⟨FinPointed.of n, v⟩ : Family M) ⟶ ⟨FinPointed.of 1, fun _ => v i⟩ :=
    ⟨FinPointed.proj n i, fun k j hk => by rw [(proj_toFun_eq_some_iff i k j).1 hk]⟩
  refine ⟨edge (toMember a), edge (toMember b), w,
    ULift.up (ComposableArrows.mk₂ (idHom h) (toMember b)),
    ULift.up (ComposableArrows.mk₂ (toMember a) g),
    (isCocartesianEdge_edge_iff _).2 (push_proj i a).symm,
    (isCocartesianEdge_edge_iff _).2 (push_proj i b).symm,
    proj_edge _, proj_edge _, hw, congrArg ULift.up (nerve.δ₂_mk₂_eq _ _),
    congrArg ULift.up (nerve.δ₀_mk₂_eq _ _), congrArg ULift.up (nerve.δ₂_mk₂_eq _ _), ?_, ?_⟩
  · rw [hwe]
    exact congrArg ULift.up (nerve.δ₀_mk₂_eq (toMember a) g)
  · refine congrArg ULift.up ((nerve.δ₁_mk₂_eq (idHom h) (toMember b)).trans
      (Eq.trans ?_ (nerve.δ₁_mk₂_eq (toMember a) g).symm))
    exact congrArg ComposableArrows.mk₁ (Subtype.ext
      ((Category.id_comp _).trans (Category.comp_id _).symm))

/-- An inequality of families over `id_⟨n⟩` lies in `W^⊗` exactly when each component lies in
`W`. -/
theorem isTensorWeakEquivalence_idHom_iff {n : ℕ} {a b : Fin n → ℕ} (h : a ≤ b) :
    IsTensorWeakEquivalence (proj ℕ) SameSupport (edge (idHom h)) ↔
      ∀ i, (0 < a i ↔ 0 < b i) := by
  have target : ∀ {v : Fin n → ℕ} (i : Fin n) {c : (total ℕ) _⦋1⦌},
      IsCocartesianEdge (proj ℕ) c →
      (proj ℕ).app _ c = finStarEdge (FinPointed.proj n i) →
      c.down.obj 0 = ⟨FinPointed.of n, v⟩ →
      c.down.obj 1 = ⟨FinPointed.of 1, fun _ => v i⟩ := by
    intro v i c hc hc' h0
    obtain ⟨a', b', f, hf, rfl⟩ := exists_edge_eq _ c hc'
    obtain rfl : a' = v := eq_of_heq (Family.mk.inj h0).2
    have hb : b' = push (FinPointed.proj n i) a' := hf ▸ (isCocartesianEdge_edge_iff f).1 hc
    exact congrArg (Family.mk _) (hb.trans (push_proj i a'))
  constructor
  · rintro ⟨m, hm, hall⟩ i
    obtain rfl : n = m := congrArg (fun z : finPointedNerve.{0} _⦋1⦌ => (z.down.obj 0 : ℕ))
      ((proj_edge (idHom h)).symm.trans hm)
    obtain ⟨c, c', w, σ, σ', hc, hc', hcp, hcp', hw, hσ2, hσ0, hσ2', hσ0', hσ1⟩ := hall i
    have v : ∀ (τ : (total ℕ) _⦋2⦌), ((total ℕ).δ 2 τ).down.obj 0 = τ.down.obj 0 ∧
        ((total ℕ).δ 2 τ).down.obj 1 = τ.down.obj 1 ∧
        ((total ℕ).δ 0 τ).down.obj 0 = τ.down.obj 1 ∧
        ((total ℕ).δ 0 τ).down.obj 1 = τ.down.obj 2 ∧
        ((total ℕ).δ 1 τ).down.obj 0 = τ.down.obj 0 ∧
        ((total ℕ).δ 1 τ).down.obj 1 = τ.down.obj 2 :=
      fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := v σ
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := v σ'
    rw [hσ2] at p1 p2
    rw [hσ0] at p3 p4
    rw [hσ2'] at q1 q2
    rw [hσ0'] at q3 q4
    have ha := target (v := a) i hc hcp (by rw [q1, ← q5, ← hσ1, p5, ← p1]; rfl)
    have hb := target (v := b) i hc' hcp' (by rw [p3, ← p2]; rfl)
    have e0 : ((underlyingι (proj ℕ)).app _ w).down.obj 0 = ⟨FinPointed.of 1, fun _ => a i⟩ := by
      rw [q3, ← q2]; exact ha
    have e1 : ((underlyingι (proj ℕ)).app _ w).down.obj 1 = ⟨FinPointed.of 1, fun _ => b i⟩ := by
      rw [q4, ← q6, ← hσ1, p6, ← p4]; exact hb
    have hw' := hw
    unfold SameSupport at hw'
    rw [e0, e1] at hw'
    exact hw' (0 : Fin 1) (0 : Fin 1)
  · intro hall
    refine isTensorWeakEquivalence_idHom_of_members h fun i => ?_
    obtain ⟨w, hw⟩ := exists_underlyingι_eq_idHom
      (show (fun _ : Fin 1 => a i) ≤ fun _ => b i from fun _ => h i)
    refine ⟨w, ?_, hw⟩
    unfold SameSupport
    rw [hw]
    exact fun _ _ => hall i

/-- An inequality of families with equal supports becomes a degenerate edge. -/
theorem supportMap_idHom_eq_degenerate {n : ℕ} {a b : Fin n → ℕ} (h : a ≤ b)
    (hab : ∀ i, (0 < a i ↔ 0 < b i)) :
    ∃ x, supportMap.app _ (edge (idHom h)) = (total Bool).σ 0 x := by
  refine ⟨ULift.up (ComposableArrows.mk₀ (support.obj ⟨FinPointed.of n, a⟩)), ?_⟩
  have he : (fun i => decide (0 < a i)) = fun i => decide (0 < b i) :=
    funext fun i => decide_eq_decide.2 (hab i)
  let c : Fin n → Bool := fun i => decide (0 < a i)
  refine (eq_edge_idHom (le_refl c) rfl (congrArg (Family.mk _) he.symm) ?_).trans
    (eq_edge_idHom (le_refl c) (e := (total Bool).σ 0
      (ULift.up (ComposableArrows.mk₀ (⟨FinPointed.of n, c⟩ : Family Bool)))) rfl rfl ?_).symm
  · exact ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl))
  · exact ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl))

/-- The support inverts `W^⊗`. -/
theorem isInvertibleEdge_supportMap {e : (total ℕ) _⦋1⦌}
    (he : IsTensorWeakEquivalence (proj ℕ) SameSupport e) :
    (total Bool).IsInvertibleEdge (supportMap.app _ e) := by
  obtain ⟨n, hn, -⟩ := id he
  obtain ⟨a, b, f, hf, rfl⟩ := exists_edge_eq _ e hn
  have h : a ≤ b := fun i => f.2 i i (by rw [hf]; rfl)
  obtain rfl : f = idHom h := Subtype.ext hf
  obtain ⟨x, hx⟩ := supportMap_idHom_eq_degenerate h ((isTensorWeakEquivalence_idHom_iff h).1 he)
  rw [hx]
  exact ⟨(Edge.InvStruct.invStructId x).ofEq rfl⟩

/-- The homotopy of the transformation from the indicators of the supports to the identity. -/
def indicatorHomotopy : total ℕ ⊗ Δ[1] ⟶ total ℕ := liftedNerveHomotopy indicatorLE

/-- At `0` the homotopy is the indicator of the support. -/
theorem ι₀_indicatorHomotopy : ι₀ ≫ indicatorHomotopy = supportMap ≫ indicatorMap := by
  ext k σ
  exact ULift.ext _ _ (congrArg (fun G : nerve (Family ℕ) ⟶ nerve (Family ℕ) => G.app k σ.down)
    (InfinityCat.ι₀_nerveHomotopy indicatorLE))

/-- At `1` the homotopy is the identity. -/
theorem ι₁_indicatorHomotopy : ι₁ ≫ indicatorHomotopy = 𝟙 (total ℕ) := by
  ext k σ
  exact ULift.ext _ _ (congrArg (fun G : nerve (Family ℕ) ⟶ nerve (Family ℕ) => G.app k σ.down)
    (InfinityCat.ι₁_nerveHomotopy indicatorLE))

/-- The homotopy stays over `N(Fin∗)`. -/
theorem indicatorHomotopy_proj : indicatorHomotopy ≫ proj ℕ = fst _ _ ≫ proj ℕ := by
  have h : InfinityCat.transformationFunctor indicatorLE ⋙ forget ℕ =
      CategoryTheory.Prod.snd (Fin 2) (Family ℕ) ⋙ forget ℕ := by
    refine CategoryTheory.Functor.hext (fun ⟨t, x⟩ => ?_) fun ⟨s, x⟩ ⟨t, y⟩ ⟨φ, f⟩ => ?_
    · fin_cases t <;> rfl
    · fin_cases s <;> fin_cases t
      · exact heq_of_eq (Category.id_comp f.1)
      · exact heq_of_eq (Category.id_comp f.1)
      · exact absurd (leOfHom φ) (show ¬ (1 : Fin 2) ≤ 0 by decide)
      · exact heq_of_eq (Category.id_comp f.1)
  ext k σ
  refine ULift.ext _ _ ?_
  exact congrArg (fun G => ((SimplexCategory.toCat.map
    (stdSimplex.objEquiv σ.2)).toFunctor.prod' σ.1.down) ⋙ G) h

/-- The components of the homotopy. -/
theorem indicatorHomotopy_component (x : Family ℕ) :
    yonedaEquiv (lift (const (ULift.up (ComposableArrows.mk₀ x) : (total ℕ) _⦋0⦌)) (𝟙 Δ[1]) ≫
      indicatorHomotopy) = edge (indicatorLE.app x) :=
  ULift.ext _ _ (InfinityCat.component_nerveHomotopy indicatorLE x)

/-- Every component of the homotopy lies in `W^⊗`. -/
theorem isTensorWeakEquivalence_indicatorLE (x : Family ℕ) :
    IsTensorWeakEquivalence (proj ℕ) SameSupport (edge (indicatorLE.app x)) := by
  obtain ⟨X, v⟩ := x
  have hle : (fun i => (decide (0 < v i)).toNat) ≤ v := fun i => by
    change (decide (0 < v i)).toNat ≤ v i
    by_cases hi : 0 < v i <;> simp [hi]; omega
  refine (?_ : edge (idHom (n := X) hle) = edge (indicatorLE.app ⟨X, v⟩)) ▸
    (isTensorWeakEquivalence_idHom_iff hle).2 fun i => ?_
  · exact rfl
  · by_cases hi : 0 < v i <;> simp [hi]

end FoundationalLemmas.MaxOrder
