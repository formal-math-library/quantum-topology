import Canon.Lemmas.InfinityCat.Filtered.Eventual
import Canon.Lemmas.InfinityCat.LeftStraighten.Pushforward

/-!
# The part of a pushforward that lies in a section

Let `q : P ⟶ D` be a map to a simplicial subset of `C`, `pr : P ⟶ E` a map with a section `s` and
`H` a homotopy over `E` from the identity of `P` to `pr ≫ s` that is constant on the section.  The
simplices of the pushforward of `q` whose part over `D` lies in the section form a simplicial
subset, on which, together with the part over `D`, the homotopy `H` defines a move.  Every
extension of this move to the whole pushforward retracts it onto that simplicial subset.

When `pr` is a trivial fibration such a homotopy exists for each section.

## Main definitions and results

* `InfinityCat.LeftStraighten.exists_contraction_of_section`
* `InfinityCat.LeftStraighten.sectionPart`, with `sectionIncl`.
* `InfinityCat.LeftStraighten.move`, with `exists_retraction_sectionPart`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open MorphismProperty SSet

namespace InfinityCat.LeftStraighten

variable {E P C B : SSet.{u}} {D : C.Subcomplex}

/-- A trivial fibration with a section is contracted onto the section by a homotopy over the base
that is constant on the section. -/
theorem exists_contraction_of_section {pr : P ⟶ E} (hpr : (monomorphisms SSet.{u}).rlp pr)
    {s : E ⟶ P} (hs : s ≫ pr = 𝟙 E) :
    ∃ H : P ⊗ Δ[1] ⟶ P, H ≫ pr = fst _ _ ≫ pr ∧ ι₀ ≫ H = 𝟙 P ∧ ι₁ ≫ H = pr ≫ s ∧
      s ▷ Δ[1] ≫ H = fst _ _ ≫ s := by
  classical
  let U := (Subcomplex.range s).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  have hs' : ∀ {d} (y : E.obj d), pr.app d (s.app d y) = y := fun y ↦
    congrArg (fun φ : E ⟶ E ↦ φ.app _ y) hs
  let f : (U : SSet.{u}) ⟶ P :=
    { app := fun d ↦ ↾fun z ↦
        if ∀ l, stdSimplex.asOrderHom z.1.2 l = 0 then z.1.1 else s.app d (pr.app d z.1.1)
      naturality := fun d d' φ ↦ by
        refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
        obtain ⟨⟨x, τ⟩, hz⟩ := z
        change ite (∀ l, stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map φ τ) l = 0) _ _ =
          P.map φ (ite (∀ l, stdSimplex.asOrderHom τ l = 0) _ _)
        by_cases h : ∀ l, stdSimplex.asOrderHom τ l = 0
        · refine (if_pos fun l ↦ h _).trans (Eq.trans ?_ (congrArg (P.map φ) (if_pos h).symm))
          rfl
        · refine Eq.trans ?_ (congrArg (P.map φ) (if_neg h).symm)
          have e : s.app d' (pr.app d' (P.map φ x)) = P.map φ (s.app d (pr.app d x)) := by
            rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
          by_cases h' : ∀ l, stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map φ τ) l = 0
          · refine (if_pos h').trans ?_
            obtain hx | hx := (Subcomplex.mem_unionProd_iff _ _ _).1 hz
            · exact absurd (fun l ↦ ((Eventual.boundary_one_const ⟨τ, hx⟩ l).trans
                ((Eventual.boundary_one_const ⟨τ, hx⟩ (φ.unop.toOrderHom 0)).symm.trans
                  (h' 0)))) h
            · obtain ⟨y, rfl⟩ := hx
              exact congrArg (fun x ↦ P.map φ (s.app d x)) (hs' y).symm
          · exact (if_neg h').trans e }
  have sq : CommSq f U.ι pr (fst P Δ[1] ≫ pr) := ⟨by
    ext d z
    change pr.app d (ite _ _ _) = pr.app d z.1.1
    split_ifs
    · rfl
    · exact hs' _⟩
  have := hpr U.ι (monomorphisms.infer_property _)
  have hU : ∀ {d} (z : (U : SSet.{u}).obj d), sq.lift.app d z.1 = f.app d z := fun z ↦
    congrArg (fun φ : (U : SSet.{u}) ⟶ P ↦ φ.app _ z) sq.fac_left
  have hmem : ∀ (ε : Fin 2) {d} (x : P.obj d),
      (x, (SSet.const (stdSimplex.obj₀Equiv.symm ε) : P ⟶ Δ[1]).app d x) ∈ U.obj d := fun ε d x ↦
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl fun h ↦ by
      obtain ⟨l, hl⟩ := h (1 - ε)
      have hl' : ε = 1 - ε := hl
      revert hl'
      fin_cases ε <;> decide)
  refine ⟨sq.lift, sq.fac_right, ?_, ?_, ?_⟩
  · refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact (hU ⟨_, hmem 0 x⟩).trans (if_pos fun l ↦ rfl)
  · refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact (hU ⟨_, hmem 1 x⟩).trans (if_neg fun h ↦ Fin.zero_ne_one (h 0).symm)
  · refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    obtain ⟨y, τ⟩ := x
    refine (hU ⟨(s.app d y, τ), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ⟨y, rfl⟩)⟩).trans ?_
    change ite _ _ _ = s.app d y
    split_ifs
    · rfl
    · exact congrArg (s.app d) (hs' y)

variable (q : P ⟶ (D : SSet.{u})) (s : E ⟶ P)

/-- The simplices of a pushforward whose part over the simplicial subset lies in the section. -/
def sectionPart : (pushforward q).total.Subcomplex where
  obj d := {t | ∀ {d'} (θ : d ⟶ d') (h : C.map θ t.1 ∈ D.obj d'),
    t.2.val θ h ∈ (Subcomplex.range s).obj d'}
  map _ _ ht _ _ _ := ht _ _

/-- The map from the source of the section into the part in the section. -/
noncomputable def sectionIncl : E ⟶ (sectionPart q s : SSet.{u}) :=
  Subcomplex.lift (s ≫ pushforwardIncl q) (by
    rintro d _ ⟨x, rfl⟩ d' θ h
    exact ⟨E.map θ x, NatTrans.naturality_apply s θ x⟩)

@[reassoc (attr := simp)]
theorem sectionIncl_ι : sectionIncl q s ≫ (sectionPart q s).ι = s ≫ pushforwardIncl q :=
  Subcomplex.lift_ι _ _

/-- The map from the source of the section is injective when the section is. -/
theorem sectionIncl_injective {pr : P ⟶ E} (hs : s ≫ pr = 𝟙 E) (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((sectionIncl q s).app d) := by
  intro x y h
  have h' : (pushforwardIncl q).app d (s.app d x) = (pushforwardIncl q).app d (s.app d y) :=
    congrArg Subtype.val h
  have e := congrArg (pr.app d) ((val_eq_of_eq q h' rfl (by
    rw [Functor.map_id_apply]; exact (q.app d (s.app d x)).2)) :)
  change pr.app d (P.map (𝟙 d) _) = pr.app d (P.map (𝟙 d) _) at e
  simp only [Functor.map_id_apply] at e
  exact (congrArg (fun φ : E ⟶ E ↦ φ.app d x) hs).symm.trans
    (e.trans (congrArg (fun φ : E ⟶ E ↦ φ.app d y) hs))

/-- Over the simplicial subset the part in the section is the image of the section. -/
theorem exists_sectionIncl_eq {d : SimplexCategoryᵒᵖ} (t : (sectionPart q s : SSet.{u}).obj d)
    (h : t.1.1 ∈ D.obj d) : ∃ x, (sectionIncl q s).app d x = t := by
  obtain ⟨x, hx⟩ := t.2 (𝟙 d) (by rw [Functor.map_id_apply]; exact h)
  exact ⟨x, Subtype.ext ((congrArg ((pushforwardIncl q).app d) hx).trans
    (exists_incl_of_mem q t.1 h))⟩

/-- The simplices on which a deformation onto the section moves the pushforward. -/
def moveDomain : (pushforward q).total.Subcomplex :=
  D.preimage (pushforward q).proj ⊔ sectionPart q s

variable {q s}

open scoped Classical in
/-- A homotopy that is constant on the section, on the part of the pushforward over the simplicial
subset, continued by the constant homotopy on the part in the section. -/
noncomputable def move (H : P ⊗ Δ[1] ⟶ P) (hH : s ▷ Δ[1] ≫ H = fst _ _ ≫ s) :
    (moveDomain q s : SSet.{u}) ⊗ Δ[1] ⟶ (pushforward q).total where
  app d := ↾fun z ↦
    if h : z.1.1.1 ∈ D.obj d then
      (pushforwardIncl q).app d
        (H.app d (z.1.1.2.val (𝟙 d) (by rw [Functor.map_id_apply]; exact h), z.2))
    else z.1.1
  naturality d d' φ := by
    refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    obtain ⟨⟨t, ht⟩, τ⟩ := z
    change dite (C.map φ t.1 ∈ D.obj d') _ _ =
      (pushforward q).total.map φ (dite (t.1 ∈ D.obj d) _ _)
    by_cases h : t.1 ∈ D.obj d
    · refine (dif_pos (show C.map φ t.1 ∈ D.obj d' from D.map φ h)).trans
        (Eq.trans ?_ (congrArg ((pushforward q).total.map φ) (dif_pos h).symm))
      refine Eq.trans ?_ (NatTrans.naturality_apply (pushforwardIncl q) φ _)
      refine congrArg ((pushforwardIncl q).app d') ?_
      refine Eq.trans ?_ (NatTrans.naturality_apply H φ
        ((t.2.val (𝟙 d) (by rw [Functor.map_id_apply]; exact h), τ) : (P ⊗ Δ[1]).obj d))
      refine congrArg (fun x ↦ H.app d' (x, (Δ[1] : SSet.{u}).map φ τ)) ?_
      exact (t.2.val_congr (θ' := 𝟙 d ≫ φ) (by simp) _).trans (t.2.map_val (𝟙 d) φ _ _).symm
    · refine Eq.trans ?_ (congrArg ((pushforward q).total.map φ) (dif_neg h).symm)
      by_cases h' : C.map φ t.1 ∈ D.obj d'
      · refine (dif_pos h').trans ?_
        obtain ht | ht := ht
        · exact absurd ht h
        · obtain ⟨y, hy⟩ := (sectionPart q s).map φ ht (𝟙 d')
            (by rw [Functor.map_id_apply]; exact h')
          refine Eq.trans ?_ (exists_incl_of_mem q ((pushforward q).total.map φ t) h')
          refine congrArg ((pushforwardIncl q).app d') ?_
          exact (congrArg (fun x ↦ H.app d' (x, (Δ[1] : SSet.{u}).map φ τ)) hy.symm).trans
            ((congrArg (fun ψ : E ⊗ Δ[1] ⟶ P ↦ ψ.app d' (y, (Δ[1] : SSet.{u}).map φ τ)) hH).trans
              hy)
      · exact dif_neg h'

variable {H : P ⊗ Δ[1] ⟶ P} {hH : s ▷ Δ[1] ≫ H = fst _ _ ≫ s}

/-- Over the simplicial subset the move is the homotopy. -/
theorem move_of_mem {d : SimplexCategoryᵒᵖ} (z : ((moveDomain q s : SSet.{u}) ⊗ Δ[1]).obj d)
    (h : z.1.1.1 ∈ D.obj d) :
    (move H hH).app d z = (pushforwardIncl q).app d
      (H.app d (z.1.1.2.val (𝟙 d) (by rw [Functor.map_id_apply]; exact h), z.2)) :=
  dif_pos h

/-- Outside the part over the simplicial subset the move is constant. -/
theorem move_of_notMem {d : SimplexCategoryᵒᵖ} (z : ((moveDomain q s : SSet.{u}) ⊗ Δ[1]).obj d)
    (h : z.1.1.1 ∉ D.obj d) : (move H hH).app d z = z.1.1 :=
  dif_neg h

/-- The move starts at the inclusion. -/
theorem ι₀_move (hH₀ : ι₀ ≫ H = 𝟙 P) : ι₀ ≫ move H hH = (moveDomain q s).ι := by
  ext d x
  obtain ⟨t, ht⟩ := x
  by_cases h : t.1 ∈ D.obj d
  · refine (move_of_mem (hH := hH) _ h).trans (Eq.trans ?_ (exists_incl_of_mem q t h))
    exact congrArg ((pushforwardIncl q).app d) (congrArg (fun φ : P ⟶ P ↦ φ.app d _) hH₀)
  · exact move_of_notMem (hH := hH) _ h

/-- The move lies over the constant homotopy of a map to another base when the homotopy does. -/
theorem move_comp {c : C ⟶ B}
    (hHc : H ≫ q ≫ D.ι ≫ c = fst _ _ ≫ q ≫ D.ι ≫ c) :
    move H hH ≫ (pushforward q).proj ≫ c =
      (moveDomain q s).ι ▷ Δ[1] ≫ fst _ _ ≫ (pushforward q).proj ≫ c := by
  ext d z
  obtain ⟨⟨t, ht⟩, τ⟩ := z
  change c.app d ((move H hH).app d (⟨t, ht⟩, τ)).1 = c.app d t.1
  by_cases h : t.1 ∈ D.obj d
  · refine (congrArg (fun y : (pushforward q).total.obj d ↦ c.app d y.1)
      (move_of_mem (hH := hH) (⟨t, ht⟩, τ) h)).trans
      ((congrArg (fun φ : P ⊗ Δ[1] ⟶ B ↦ φ.app d (_, τ)) hHc).trans ?_)
    exact congrArg (fun y : (pushforward q).total.obj d ↦ c.app d y.1) (exists_incl_of_mem q t h)
  · exact congrArg (fun y : (pushforward q).total.obj d ↦ c.app d y.1)
      (move_of_notMem (hH := hH) (⟨t, ht⟩, τ) h)

/-- The component of the move at a vertex over the simplicial subset is a component of the
homotopy. -/
theorem component_move_of_mem (k : (moveDomain q s : SSet.{u}) _⦋0⦌)
    (hk : k.1.1 ∈ D.obj (op ⦋0⦌)) :
    lift (SSet.const k) (𝟙 Δ[1]) ≫ move H hH =
      lift (SSet.const (k.1.2.val (𝟙 _) (by rw [Functor.map_id_apply]; exact hk))) (𝟙 Δ[1]) ≫
        H ≫ pushforwardIncl q := by
  ext d x
  have h : C.map (SimplexCategory.const d.unop ⦋0⦌ 0).op k.1.1 ∈ D.obj d := D.map _ hk
  refine (move_of_mem (hH := hH) _ h).trans (congrArg ((pushforwardIncl q).app d) ?_)
  refine congrArg (fun y ↦ H.app d (y, x)) ?_
  exact (k.1.2.val_congr (θ' := 𝟙 _ ≫ (SimplexCategory.const d.unop ⦋0⦌ 0).op) (by simp) _).trans
    (k.1.2.map_val (𝟙 _) _ _ _).symm

/-- The component of the move at a vertex outside the part over the simplicial subset is
constant. -/
theorem component_move_of_notMem (k : (moveDomain q s : SSet.{u}) _⦋0⦌)
    (hk : k.1.1 ∉ D.obj (op ⦋0⦌)) :
    lift (SSet.const k) (𝟙 Δ[1]) ≫ move H hH = SSet.const k.1 := by
  ext d x
  refine move_of_notMem (hH := hH) _ fun h ↦ hk ?_
  change C.map (SimplexCategory.const d.unop ⦋0⦌ 0).op k.1.1 ∈ D.obj d at h
  have h' := D.map (SimplexCategory.const ⦋0⦌ d.unop 0).op h
  change C.map _ (C.map _ k.1.1) ∈ D.obj _ at h'
  rw [← Functor.map_comp_apply] at h'
  rwa [show (SimplexCategory.const d.unop ⦋0⦌ 0).op ≫ (SimplexCategory.const ⦋0⦌ d.unop 0).op =
      𝟙 (op ⦋0⦌) from congrArg Quiver.Hom.op (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 ⦋0⦌)),
    Functor.map_id_apply] at h'

/-- An extension of the move to the whole pushforward, over the constant homotopy of a map to
another base from which the simplicial subset is pulled back, retracts it at its end onto the part
in the section. -/
theorem exists_retraction_sectionPart {pr : P ⟶ E} (hH₁ : ι₁ ≫ H = pr ≫ s) {c : C ⟶ B}
    {T : B.Subcomplex} (hD : D = T.preimage c)
    (R : (pushforward q).total ⊗ Δ[1] ⟶ (pushforward q).total)
    (hR : R ≫ (pushforward q).proj ≫ c = fst _ _ ≫ (pushforward q).proj ≫ c)
    (hRu : (moveDomain q s).ι ▷ Δ[1] ≫ R = move H hH) :
    ∃ r : (pushforward q).total ⟶ (sectionPart q s : SSet.{u}),
      r ≫ (sectionPart q s).ι = ι₁ ≫ R ∧ (sectionPart q s).ι ≫ r = 𝟙 _ := by
  let e₀ := sectionPart q s
  let one {d} (t : (pushforward q).total.obj d) : (Δ[1] : SSet.{u}).obj d :=
    (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (pushforward q).total ⟶ Δ[1]).app d t
  have hval : ∀ {d} (t : (pushforward q).total.obj d) (ht : t ∈ (moveDomain q s).obj d),
      (ι₁ ≫ R).app d t = (move H hH).app d (⟨t, ht⟩, one t) := fun {d} t ht ↦
    congrArg (fun φ : (moveDomain q s : SSet.{u}) ⊗ Δ[1] ⟶ (pushforward q).total ↦
      φ.app d (⟨t, ht⟩, one t)) hRu
  have hend : ∀ {d} (t : (pushforward q).total.obj d) (h : t.1 ∈ D.obj d),
      (ι₁ ≫ R).app d t = (pushforwardIncl q).app d (s.app d (pr.app d
        (t.2.val (𝟙 d) (by rw [Functor.map_id_apply]; exact h)))) := fun {d} t h ↦
    ((hval t (Or.inl h)).trans (move_of_mem (hH := hH) _ h)).trans
      (congrArg ((pushforwardIncl q).app d) (congrArg (fun φ : P ⟶ P ↦ φ.app d _) hH₁))
  have hRe₀ : Subcomplex.range (ι₁ ≫ R) ≤ e₀ := by
    rintro d _ ⟨t, rfl⟩ d' θ h
    have h' : ((pushforward q).total.map θ t).1 ∈ D.obj d' := by
      have e := congrArg (fun φ : (pushforward q).total ⊗ Δ[1] ⟶ B ↦ φ.app d (t, one t)) hR
      subst hD
      change c.app d' (C.map θ t.1) ∈ T.obj d'
      rw [NatTrans.naturality_apply, ← show c.app d ((ι₁ ≫ R).app d t).1 = c.app d t.1 from e,
        ← NatTrans.naturality_apply]
      exact h
    have e := hend _ h'
    rw [NatTrans.naturality_apply] at e
    refine ⟨E.map (𝟙 d') (pr.app d' (((pushforward q).total.map θ t).2.val (𝟙 d')
      (by rw [Functor.map_id_apply]; exact h'))), ?_⟩
    rw [NatTrans.naturality_apply s]
    exact ((val_eq_of_eq q e rfl (by rw [Functor.map_id_apply]; exact h)).symm).trans
      (((ι₁ ≫ R).app d t).2.val_congr (Category.comp_id θ) _)
  refine ⟨Subcomplex.lift (ι₁ ≫ R) hRe₀, Subcomplex.lift_ι _ _, ?_⟩
  rw [← cancel_mono e₀.ι, Category.assoc, Subcomplex.lift_ι, Category.id_comp]
  ext d x
  obtain ⟨t, ht⟩ := x
  refine (hval t (Or.inr ht)).trans ?_
  by_cases h : t.1 ∈ D.obj d
  · refine (move_of_mem (hH := hH) _ h).trans
      (Eq.trans (congrArg ((pushforwardIncl q).app d) ?_) (exists_incl_of_mem q t h))
    obtain ⟨y, hy⟩ := ht (𝟙 d) (by rw [Functor.map_id_apply]; exact h)
    rw [← hy]
    exact congrArg (fun ψ : E ⊗ Δ[1] ⟶ P ↦ ψ.app d (y, _)) hH
  · exact move_of_notMem (hH := hH) _ h

/-- Through a retraction, a map to `C` lifts to the part in the section relative to a lift into
the section, when the pushforward is a trivial fibration. -/
theorem exists_lift_sectionPart (hQ : (monomorphisms SSet.{u}).rlp (pushforward q).proj)
    {r : (pushforward q).total ⟶ (sectionPart q s : SSet.{u})}
    (hir : (sectionPart q s).ι ≫ r = 𝟙 _) {c : C ⟶ B}
    (hrc : r ≫ (sectionPart q s).ι ≫ (pushforward q).proj ≫ c = (pushforward q).proj ≫ c)
    {K L : SSet.{u}} (k : L ⟶ K) [Mono k] (κ : K ⟶ C) (l₀ : L ⟶ E)
    (h : l₀ ≫ s ≫ q ≫ D.ι = k ≫ κ) :
    ∃ l : K ⟶ (sectionPart q s : SSet.{u}),
      l ≫ (sectionPart q s).ι ≫ (pushforward q).proj ≫ c = κ ≫ c ∧
        k ≫ l = l₀ ≫ sectionIncl q s ∧
          ∃ l' : K ⟶ (pushforward q).total, l' ≫ (pushforward q).proj = κ ∧ l = l' ≫ r := by
  have := hQ k (monomorphisms.infer_property k)
  have sq : CommSq (l₀ ≫ s ≫ pushforwardIncl q) k (pushforward q).proj κ :=
    ⟨by rw [Category.assoc, Category.assoc, pushforwardIncl_proj, h]⟩
  refine ⟨sq.lift ≫ r, by rw [Category.assoc, hrc, reassoc_of% sq.fac_right], ?_, sq.lift,
    sq.fac_right, rfl⟩
  rw [← Category.assoc, sq.fac_left]
  simp only [Category.assoc]
  rw [← sectionIncl_ι_assoc, hir, Category.comp_id]

end InfinityCat.LeftStraighten
