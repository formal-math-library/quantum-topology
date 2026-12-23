import Canon.Lemmas.InfinityCat.PrLDuality.ArrowsInto
import Canon.Lemmas.InfinityCat.PrLDuality.CounitFamily

/-!
# Mates of families of adjoint functors

A mate of families `F : C ⊗ K ⟶ D` and `G : D ⊗ K ⟶ C` sends an arrow `c ⟶ G d` to an arrow
`F c ⟶ d`, naturally in all simplices, and is terminal at the identity arrows.  Mates restrict
along maps of the parameters and compose strictly.

## Main definitions and results

* `InfinityCat.IsMate`, `InfinityCat.IsMate.restrict`, `InfinityCat.isMate_id`.
* `InfinityCat.IsMate.homMk_eq`: the mate of an arrow in the homotopy category.
* `InfinityCat.IsMate.comp`: composition.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

variable {C D E K K' : SSet.{u}}

/-- All objects of `D` have terminal arrows from values of `f`. -/
def HasTerminalArrows (f : C ⟶ D) : Prop :=
  ∀ d : D _⦋0⦌, ∃ c α, D.δ 1 α = f.app _ c ∧ D.δ 0 α = d ∧ IsTerminalArrow f c α

/-- `ψ` is a mate of `F` and `G`: it takes arrows into values of `G` to arrows out of values of
`F`, and the identity arrows to terminal arrows. -/
structure IsMate (F : C ⊗ K ⟶ D) (G : D ⊗ K ⟶ C) (ψ : arrowsTo G ⊗ Δ[1] ⟶ D) : Prop where
  /-- The arrows start at the values of `F` at the sources. -/
  start : ι₀ ≫ ψ = lift (arrowsTo.source G) (arrowsTo.base G ≫ snd D K) ≫ F
  /-- The arrows end at the objects. -/
  finish : ι₁ ≫ ψ = arrowsTo.base G ≫ fst D K
  /-- The identity arrows go to terminal arrows. -/
  terminal : ∀ x : (D ⊗ K : SSet.{u}) _⦋0⦌, IsTerminalArrow (memberAt F x.2) (G.app _ x)
    (homotopyTrace ((arrowsTo.idArrow G ▷ Δ[1]) ≫ ψ) x)

variable {F : C ⊗ K ⟶ D} {G : D ⊗ K ⟶ C} {ψ : arrowsTo G ⊗ Δ[1] ⟶ D}

/-- The values of a mate at the identity arrows form a counit family. -/
theorem IsMate.isCounitFamily (h : IsMate F G ψ) :
    IsCounitFamily F G ((arrowsTo.idArrow G ▷ Δ[1]) ≫ ψ) := by
  refine ⟨?_, ?_, h.terminal⟩
  · rw [ι₀_comp_assoc, h.start, ← Category.assoc, comp_lift, arrowsTo.idArrow_source,
      ← Category.assoc, arrowsTo.idArrow_base, Category.id_comp]
  · rw [ι₁_comp_assoc, h.finish, ← Category.assoc, arrowsTo.idArrow_base, Category.id_comp]

/-- The member at a vertex of a restricted family. -/
theorem memberAt_restrict (F : C ⊗ K ⟶ D) (φ : K' ⟶ K) (k : K' _⦋0⦌) :
    memberAt ((C ◁ φ) ≫ F) k = memberAt F (φ.app _ k) := by
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ F) ?_)
  rw [lift_whiskerLeft, const_comp]

/-- The mate of a restriction along a map of the parameters. -/
noncomputable def restrictMate (ψ : arrowsTo G ⊗ Δ[1] ⟶ D) (φ : K' ⟶ K) :
    arrowsTo ((D ◁ φ) ≫ G) ⊗ Δ[1] ⟶ D :=
  (arrowsTo.map (D ◁ φ) rfl ▷ Δ[1]) ≫ ψ

/-- Mates restrict along maps of the parameters. -/
theorem IsMate.restrict (h : IsMate F G ψ) (φ : K' ⟶ K) :
    IsMate ((C ◁ φ) ≫ F) ((D ◁ φ) ≫ G) (restrictMate ψ φ) := by
  refine ⟨?_, ?_, fun x => ?_⟩
  · rw [restrictMate, ι₀_comp_assoc, h.start, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ F) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst, whiskerLeft_fst, arrowsTo.map_source]
    · rw [Category.assoc, lift_snd, ← Category.assoc, arrowsTo.map_base, Category.assoc,
        Category.assoc, whiskerLeft_snd, whiskerLeft_snd, lift_snd_assoc, Category.assoc]
  · rw [restrictMate, ι₁_comp_assoc, h.finish, ← Category.assoc, arrowsTo.map_base,
      Category.assoc, whiskerLeft_fst]
  · rw [memberAt_restrict, restrictMate, ← comp_whiskerRight_assoc, arrowsTo.idArrow_map,
      comp_whiskerRight_assoc, homotopyTrace_whiskerRight]
    exact h.terminal ((D ◁ φ).app _ x)

/-- The arrow of a vertex of arrows into values. -/
noncomputable abbrev arrowsTo.arrow {Z : SSet.{u}} {g : Z ⟶ C}
    (w : (arrowsTo g) _⦋0⦌) : C _⦋1⦌ :=
  homotopyTrace (arrowsTo.homotopy (𝟙 (arrowsTo g))) w

/-- In the homotopy category the mate of an arrow `a : c ⟶ G d` is the image of `a` under `F`
followed by the counit. -/
theorem IsMate.homMk_eq [Quasicategory D] (h : IsMate F G ψ) (w : (arrowsTo G) _⦋0⦌)
    {c : C _⦋0⦌} {z : (D ⊗ K : SSet.{u}) _⦋0⦌} (hz : (arrowsTo.base G).app _ w = z)
    (a : Edge c (G.app _ z)) (ha : a.edge = arrowsTo.arrow w)
    (α : Edge ((memberAt F z.2).app _ (G.app _ z)) z.1)
    (hα : α.edge = homotopyTrace ((arrowsTo.idArrow G ▷ Δ[1]) ≫ ψ) z)
    (β : Edge ((memberAt F z.2).app _ c) z.1) (hβ : β.edge = homotopyTrace ψ w) :
    (SSet.Truncated.mapHomotopyCategory ((truncation 2).map (memberAt F z.2))).map
        (HomotopyCategory.homMk a.toTruncated) ≫ HomotopyCategory.homMk α.toTruncated =
      HomotopyCategory.homMk β.toTruncated := by
  subst hz
  obtain ⟨H, hHb, -, hHs, hH₀, hH₁⟩ := arrowsTo.exists_contraction G
  let W := arrowsTo G
  let i : Fin 2 → (Δ[1] : SSet.{u}) _⦋0⦌ := fun j => stdSimplex.obj₀Equiv.symm j
  let q : Edge (X := (Δ[1] : SSet.{u})) (i 0) (i 1) :=
    Edge.mk (SSet.yonedaEquiv (𝟙 Δ[1])) (SSet.stdSimplex.ext _ _ fun j => by fin_cases j; rfl)
      (SSet.stdSimplex.ext _ _ fun j => by fin_cases j; rfl)
  have h₀ : H.app _ (i 0, w) = w :=
    (congrArg (fun y => H.app _ (y, w)) (SSet.stdSimplex.ext _ _ fun _ => rfl)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hH₀ (op ⦋0⦌)) w)
  have h₁ : H.app _ (i 1, w) = (arrowsTo.idArrow G).app _ ((arrowsTo.base G).app _ w) :=
    (congrArg (fun y => H.app _ (y, w)) (SSet.stdSimplex.ext _ _ fun _ => rfl)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hH₁ (op ⦋0⦌)) w)
  let p : Edge w ((arrowsTo.idArrow G).app _ ((arrowsTo.base G).app _ w)) :=
    ((LocalizationExistence.pairEdge q (Edge.id w)).map H).ofEq h₀ h₁
  have hp : p.edge = H.app _ (q.edge, W.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op w) :=
    congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => H.app _ (q.edge, W.map φ.op w)) (Subsingleton.elim _ _)
  have hb : (arrowsTo.base G).app _ p.edge =
      (D ⊗ K : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
        ((arrowsTo.base G).app _ w) := by
    rw [hp]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hHb (op ⦋1⦌)) _).trans
      (NatTrans.naturality_apply (arrowsTo.base G) _ w)
  refine (HoCat.square_congr (LocalizationExistence.homMk_square ψ p q) ?_ ?_ ?_ ?_).trans
    ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id (V := (truncation 2).obj D)
      ((arrowsTo.base G).app _ w).1)).trans (Category.comp_id _))
  · have hs : (arrowsTo.source G).app _ p.edge = a.edge := by
      rw [hp]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hHs (op ⦋1⦌)) _).trans ha.symm
    refine Eq.trans ?_ (Eq.trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app h.start (op ⦋1⦌)) p.edge) ?_)
    · exact congrArg (fun y => ψ.app _ (p.edge, y)) (SSet.stdSimplex.ext _ _ fun _ => rfl)
    · change F.app _ ((arrowsTo.source G).app _ p.edge,
        ((arrowsTo.base G).app _ p.edge).2) = F.app _ (a.edge, _)
      rw [hs, hb]
      rfl
  · refine Eq.trans ?_ hα.symm
    change ψ.app _ ((Edge.id ((arrowsTo.idArrow G).app _ _)).edge, q.edge) = ψ.app _
      ((arrowsTo.idArrow G).app _ ((D ⊗ K : SSet.{u}).map _ _), q.edge)
    rw [NatTrans.naturality_apply]
    exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => ψ.app _ (W.map φ.op _, q.edge)) (Subsingleton.elim _ _)
  · refine Eq.trans ?_ hβ.symm
    exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => ψ.app _ (W.map φ.op w, q.edge)) (Subsingleton.elim _ _)
  · refine Eq.trans ?_ (Eq.trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app h.finish (op ⦋1⦌)) p.edge) ?_)
    · exact congrArg (fun y => ψ.app _ (p.edge, y)) (SSet.stdSimplex.ext _ _ fun _ => rfl)
    · change ((arrowsTo.base G).app _ p.edge).1 = (Edge.id (X := D) _).edge
      rw [hb]
      exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => D.map φ.op _) (Subsingleton.elim _ _)

/-- An arrow to an object with terminal arrows that is universal in the homotopy categories is
terminal. -/
theorem IsHomUniversal.isTerminalArrow_of_hasTerminalArrows [Quasicategory C] [Quasicategory D]
    {f : C ⟶ D} (hex : HasTerminalArrows f) {c : C _⦋0⦌} {d : D _⦋0⦌} {α : Edge (f.app _ c) d}
    (hα : IsHomUniversal f α) : IsTerminalArrow f c α.edge := by
  obtain ⟨c₀, α₀, h₁, h₀, ht⟩ := hex d
  exact hα.isTerminalArrow
    (IsTerminalArrow.isHomUniversal hex (Edge.mk α₀ h₁ h₀) ht) ht

/-- Identity arrows are terminal when terminal arrows exist. -/
theorem isTerminalArrow_id [Quasicategory C] (hex : HasTerminalArrows (𝟙 C)) (c : C _⦋0⦌) :
    IsTerminalArrow (𝟙 C) c (C.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op c) := by
  let α : Edge ((𝟙 C : C ⟶ C).app _ c) c := Edge.id c
  have hα : IsHomUniversal (𝟙 C) α := fun x => by
    refine Eq.mpr (congrArg Function.Bijective (funext fun m => ?_)) Function.bijective_id
    obtain ⟨p, rfl⟩ := TwoCells.exists_homMk_eq m
    exact (congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)
  have h := hα.isTerminalArrow_of_hasTerminalArrows hex
  exact Eq.mpr (congrArg (IsTerminalArrow _ _) (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => C.map φ.op c)
    (Subsingleton.elim _ _))) h

/-- The arrows into the objects form a mate of the identity families. -/
theorem isMate_id [Quasicategory C] (hex : HasTerminalArrows (𝟙 C)) :
    IsMate (fst C K) (fst C K) (arrowsTo.homotopy (𝟙 (arrowsTo (fst C K)))) := by
  refine ⟨?_, ?_, fun x => ?_⟩
  · rw [lift_fst]
    rfl
  · rw [arrowsTo.ι₁_homotopy, Category.id_comp]
  · rw [← arrowsTo.homotopy_comp, Category.comp_id, arrowsTo.homotopy_idArrow,
      memberAt, lift_fst, homotopyTrace_fst]
    refine Eq.mpr (congrArg (IsTerminalArrow _ _) ?_) (isTerminalArrow_id hex _)
    exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => C.map φ.op _) (Subsingleton.elim _ _)

variable {F' : D ⊗ K ⟶ E} {G' : E ⊗ K ⟶ D} {ψ' : arrowsTo G' ⊗ Δ[1] ⟶ E}

/-- The composite of two families of functors over one parameter. -/
noncomputable abbrev compFamily (F : C ⊗ K ⟶ D) (F' : D ⊗ K ⟶ E) : C ⊗ K ⟶ E :=
  lift F (snd C K) ≫ F'

/-- The member at a vertex of a composite family. -/
theorem memberAt_compFamily (F : C ⊗ K ⟶ D) (F' : D ⊗ K ⟶ E) (k : K _⦋0⦌) :
    memberAt (compFamily F F') k = memberAt F k ≫ memberAt F' k := by
  simp only [memberAt, compFamily, ← Category.assoc, comp_lift, lift_snd, Category.comp_id,
    comp_const]

/-- The arrows into values of a composite, as arrows into values of the last family. -/
noncomputable def outerArrows (G : D ⊗ K ⟶ C) (G' : E ⊗ K ⟶ D) :
    arrowsTo (compFamily G' G) ⟶ arrowsTo G :=
  arrowsTo.map (lift G' (snd E K)) rfl

/-- The mates of the arrows into values of a composite, as arrows into values of the first
family. -/
noncomputable def innerArrows (h : IsMate F G ψ) (G' : E ⊗ K ⟶ D) :
    arrowsTo (compFamily G' G) ⟶ arrowsTo G' :=
  arrowsTo.mk (arrowsTo.base _) ((outerArrows G G' ▷ Δ[1]) ≫ ψ) (by
    rw [ι₁_comp_assoc, h.finish, outerArrows, ← Category.assoc, arrowsTo.map_base,
      Category.assoc, lift_fst])

/-- The composite of two mates. -/
noncomputable def compMate (h : IsMate F G ψ) (ψ' : arrowsTo G' ⊗ Δ[1] ⟶ E) :
    arrowsTo (compFamily G' G) ⊗ Δ[1] ⟶ E :=
  (innerArrows h G' ▷ Δ[1]) ≫ ψ'

/-- Mates compose. -/
theorem IsMate.comp [Quasicategory C] [Quasicategory D] [Quasicategory E] (h : IsMate F G ψ)
    (h' : IsMate F' G' ψ') (hex : ∀ k, HasTerminalArrows (memberAt F k))
    (hex' : ∀ k, HasTerminalArrows (memberAt F' k))
    (hex'' : ∀ k, HasTerminalArrows (memberAt (compFamily F F') k)) :
    IsMate (compFamily F F') (compFamily G' G) (compMate h ψ') := by
  have hb : innerArrows h G' ≫ arrowsTo.base G' = arrowsTo.base (compFamily G' G) :=
    arrowsTo.mk_base _ _ _
  refine ⟨?_, ?_, fun x => ?_⟩
  · rw [compMate, ι₀_comp_assoc, h'.start, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ F') ?_
    have hs : innerArrows h G' ≫ arrowsTo.source G' =
        lift (arrowsTo.source (compFamily G' G))
          (arrowsTo.base (compFamily G' G) ≫ snd E K) ≫ F := by
      rw [arrowsTo.comp_source, innerArrows, arrowsTo.homotopy_mk, ι₀_comp_assoc, h.start,
        ← Category.assoc, outerArrows, comp_lift, arrowsTo.map_source, ← Category.assoc,
        arrowsTo.map_base, Category.assoc, lift_snd]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, hs, Category.assoc, lift_fst]
    · rw [Category.assoc, lift_snd, ← Category.assoc, hb, Category.assoc, lift_snd, lift_snd]
  · rw [compMate, ι₁_comp_assoc, h'.finish, ← Category.assoc, hb]
  · obtain ⟨e, k⟩ := x
    let b : D _⦋0⦌ := G'.app _ (e, k)
    let c : C _⦋0⦌ := G.app _ (b, k)
    let x₁ : (D ⊗ K : SSet.{u}) _⦋0⦌ := (b, k)
    let x' : (E ⊗ K : SSet.{u}) _⦋0⦌ := (e, k)
    have hc : (memberAt F k).app _ c = F.app _ (c, k) :=
      congrArg (fun l => F.app _ (c, l)) (const_app_zero k c)
    let β₁ : Edge ((memberAt F k).app _ c) b :=
      (MapEdge.component ((arrowsTo.idArrow G ▷ Δ[1]) ≫ ψ) h.isCounitFamily.start
        h.isCounitFamily.finish x₁).ofEq hc.symm rfl
    have hu₁ : IsHomUniversal (memberAt F k) β₁ :=
      IsTerminalArrow.isHomUniversal (hex k) β₁ (h.terminal x₁)
    have hb' : (memberAt F' k).app _ b = F'.app _ (b, k) :=
      congrArg (fun l => F'.app _ (b, l)) (const_app_zero k b)
    let α' : Edge ((memberAt F' k).app _ b) e :=
      (MapEdge.component ((arrowsTo.idArrow G' ▷ Δ[1]) ≫ ψ') h'.isCounitFamily.start
        h'.isCounitFamily.finish x').ofEq hb'.symm rfl
    have hu' : IsHomUniversal (memberAt F' k) α' :=
      IsTerminalArrow.isHomUniversal (hex' k) α' (h'.terminal x')
    let w : (arrowsTo G') _⦋0⦌ :=
      (innerArrows h G').app _ ((arrowsTo.idArrow (compFamily G' G)).app _ x')
    have hw : (arrowsTo.base G').app _ w = x' :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hb (op ⦋0⦌)) _).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app
          (arrowsTo.idArrow_base (g := compFamily G' G))
          (op ⦋0⦌)) x')
    have hwa : β₁.edge = arrowsTo.arrow w := by
      refine Eq.symm ((homotopyTrace_whiskerRight (arrowsTo.idArrow (compFamily G' G) ≫
        innerArrows h G') (arrowsTo.homotopy (𝟙 _)) x').symm.trans ?_)
      rw [← arrowsTo.homotopy_comp, Category.comp_id, arrowsTo.homotopy_comp, innerArrows,
        arrowsTo.homotopy_mk, ← comp_whiskerRight_assoc, outerArrows, arrowsTo.idArrow_map,
        comp_whiskerRight_assoc, homotopyTrace_whiskerRight]
      rfl
    obtain ⟨β, hβ⟩ : ∃ β : Edge ((memberAt F' k).app _ ((memberAt F k).app _ c)) e,
        β.edge = homotopyTrace ψ' w := by
      refine ⟨Edge.mk _ ?_ ?_, rfl⟩
      · refine ((δ_one_component ψ' w).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app h'.start (op ⦋0⦌)) w)).trans ?_
        refine (congrArg₂ (fun p q => F'.app _ (p, q)) ?_ (congrArg Prod.snd hw)).trans
          (congrArg (fun l => F'.app _ ((memberAt F k).app _ c, l)) (const_app_zero k _)).symm
        refine Eq.trans ?_ β₁.src_eq
        rw [hwa]
        exact (δ_one_component (arrowsTo.homotopy (𝟙 (arrowsTo G'))) w).symm
      · exact ((δ_zero_component ψ' w).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app h'.finish (op ⦋0⦌)) w)).trans
            (congrArg Prod.fst hw)
    have hclass := h'.homMk_eq w hw β₁ hwa α' rfl β hβ
    have hu : IsHomUniversal (memberAt F k ≫ memberAt F' k) (c := c) β := fun y => by
      refine Eq.mpr (congrArg Function.Bijective (funext fun m => ?_))
        ((hu' ((memberAt F k).app _ y)).comp (hu₁ y))
      obtain ⟨p, rfl⟩ := TwoCells.exists_homMk_eq m
      refine ((congrArg (_ ≫ ·) hclass.symm).trans (Category.assoc _ _ _).symm).trans
        (congrArg (· ≫ HomotopyCategory.homMk α'.toTruncated) ?_)
      dsimp only
      exact ((SSet.Truncated.mapHomotopyCategory ((truncation 2).map (memberAt F' k))).map_comp
        ((SSet.Truncated.mapHomotopyCategory ((truncation 2).map (memberAt F k))).map
          (HomotopyCategory.homMk p.toTruncated)) (HomotopyCategory.homMk β₁.toTruncated)).symm
    have hex₀ : HasTerminalArrows (memberAt F k ≫ memberAt F' k) :=
      memberAt_compFamily F F' k ▸ hex'' k
    refine Eq.mpr (congrArg₂ (IsTerminalArrow · ((compFamily G' G).app _ x') ·)
      (memberAt_compFamily F F' k) ?_) (hu.isTerminalArrow_of_hasTerminalArrows hex₀)
    refine Eq.trans ?_ hβ.symm
    rw [compMate, ← comp_whiskerRight_assoc]
    exact homotopyTrace_whiskerRight _ ψ' _

end InfinityCat
