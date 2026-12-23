import Canon.Lemmas.InfinityCat.PrLDuality.InvertibleExtension
import Canon.Lemmas.InfinityCat.PrLDuality.Mate

/-!
# Counit families along invertible homotopies

A counit family moves along a homotopy of its family of right adjoints with invertible edges,
without changing on a simplicial subset where the homotopy is constant.

## Main results

* `InfinityCat.IsCounitFamily.exists_of_homotopy`.

See more: Lurie, *Higher topos theory*, Proposition 5.2.6.2.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

variable {C D K : SSet.{u}}

/-- The edge of a homotopy at a vertex is its value at the top simplex of the interval. -/
theorem homotopyTrace_eq_app {B : SSet.{u}} (H : B ⊗ Δ[1] ⟶ D) (x : B _⦋0⦌) :
    homotopyTrace H x = H.app _ (B.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x,
      SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) :=
  rfl

/-- A counit family moves along an invertible homotopy of the right adjoints, and stays the same
where the homotopy is constant. -/
theorem IsCounitFamily.exists_of_homotopy [Quasicategory C] [Quasicategory D] {F : C ⊗ K ⟶ D}
    {G : D ⊗ K ⟶ C} {ε : (D ⊗ K) ⊗ Δ[1] ⟶ D} (h : IsCounitFamily F G ε)
    (hex : ∀ k, HasTerminalArrows (memberAt F k)) (G' : D ⊗ K ⟶ C)
    (H : (D ⊗ K) ⊗ Δ[1] ⟶ C) (hH₀ : ι₀ ≫ H = G) (hH₁ : ι₁ ≫ H = G')
    (A : (D ⊗ K).Subcomplex) (hA : (A.ι ▷ Δ[1]) ≫ H = fst _ _ ≫ A.ι ≫ G)
    (hinv : ∀ z, C.IsInvertibleEdge (homotopyTrace H z)) :
    ∃ ε', IsCounitFamily F G' ε' ∧ (A.ι ▷ Δ[1]) ≫ ε' = (A.ι ▷ Δ[1]) ≫ ε := by
  let Z : SSet.{u} := D ⊗ K
  let H' : Z ⊗ Δ[1] ⟶ D := lift H (fst Z Δ[1] ≫ snd D K) ≫ F
  let w : Δ[1] ⊗ Z ⟶ D := lift (snd Δ[1] Z) (fst Δ[1] Z) ≫ ε
  obtain ⟨k, hk₀, hk₁⟩ := exists_cylinder_ends (T := Z)
    (lift (snd Δ[1] Z) (fst Δ[1] Z) ≫ H') (snd Δ[1] Z ≫ fst D K)
  let P : (Δ[1] ⊗ Z : SSet.{u}).Subcomplex := A.preimage (snd Δ[1] Z)
  have hw₀ : ∀ d (z : Z.obj d), w.app d (endSimplex d 0, z) =
      F.app d (G.app d z, (z : D.obj d × K.obj d).2) := fun d z =>
    ConcreteCategory.congr_hom (NatTrans.congr_app h.start d) z
  have hw₁ : ∀ d (z : Z.obj d), w.app d (endSimplex d 1, z) = (z : D.obj d × K.obj d).1 :=
    fun d z => ConcreteCategory.congr_hom (NatTrans.congr_app h.finish d) z
  have hHA : ∀ d (z : Z.obj d) (_ : z ∈ A.obj d) (s : (Δ[1] : SSet.{u}).obj d),
      H'.app d (z, s) = F.app d (G.app d z, (z : D.obj d × K.obj d).2) := fun d z hz s => by
    let y : ((A : SSet.{u}) ⊗ Δ[1] : SSet.{u}).obj d := (⟨z, hz⟩, s)
    exact congrArg (fun y => F.app d (y, (z : D.obj d × K.obj d).2))
      (ConcreteCategory.congr_hom (NatTrans.congr_app hA d) y)
  obtain ⟨g, hgE, hgP⟩ := exists_cylinder_sup k (Δ[1] ◁ P.ι ≫ snd _ _ ≫ w) (by
    rintro d s ⟨t, z⟩ ha hb
    obtain ⟨i, rfl⟩ : ∃ i, t = endSimplex d i := exists_eq_of_mem_endsSub ha
    obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
    · exact (hk₀ d s z ha).trans ((hHA d z hb s).trans (hw₀ d z).symm)
    · exact (hk₁ d s z ha).trans (hw₁ d z).symm)
  let A' : (Δ[1] ⊗ Z : SSet.{u}).Subcomplex := endsSub Z ⊔ P
  have hA' : ∀ b, b ∈ A'.obj (op ⦋0⦌) := fun b => Or.inl (vertex_mem_endsSub b)
  have hH' : ∀ z : Z _⦋0⦌, D.IsInvertibleEdge (homotopyTrace H' z) := fun z => by
    refine cast (congrArg D.IsInvertibleEdge ?_)
      (LocalizationExistence.isInvertibleEdge_app (memberAt F z.2) (hinv z))
    exact congrArg (fun y => F.app _ (homotopyTrace H z, y))
      (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => K.map φ.op z.2) (Subsingleton.elim _ _))
  obtain ⟨l, hlA, hl₀⟩ := exists_extension_zero_of_invertible A' hA' g w (by
      refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ ?_)
      rintro ⟨⟨t, z⟩, ha | hb⟩
      · obtain ⟨i, rfl⟩ : ∃ i, t = endSimplex d i := exists_eq_of_mem_endsSub ha
        obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
        · refine ((hgE d (endSimplex d 0) _ ha).trans (hk₀ d _ z ha)).trans
            (Eq.trans ?_ (hw₀ d z).symm)
          exact congrArg (fun y => F.app d (y, (z : D.obj d × K.obj d).2))
            (ConcreteCategory.congr_hom (NatTrans.congr_app hH₀ d) z)
        · exact ((hgE d (endSimplex d 0) _ ha).trans (hk₁ d _ z ha)).trans (hw₁ d z).symm
      · exact hgP d (endSimplex d 0) _ hb)
    fun n b _ hbA => by
      let b₀ : (Δ[1] ⊗ Z : SSet.{u}) _⦋0⦌ :=
        (Δ[1] ⊗ Z : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b
      have hb₀ : b₀ = (endSimplex (op ⦋0⦌) 0, b₀.2) :=
        Prod.ext (SSet.stdSimplex.ext _ _ fun _ =>
          (ends_of_notMem_endsSub fun h => hbA (Or.inl h)).1) rfl
      refine cast (congrArg D.IsInvertibleEdge (Eq.symm ?_)) (hH' b₀.2)
      let v : (A' : SSet.{u}) _⦋0⦌ := ⟨(endSimplex (op ⦋0⦌) 0, b₀.2), hA' _⟩
      refine Eq.trans (congrArg (fun y : (A' : SSet.{u}) _⦋0⦌ =>
        SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const y) ≫ g)) (Subtype.ext hb₀ : _ = v)) ?_
      let c : SimplexCategory.mk 1 ⟶ SimplexCategory.mk 0 := SimplexCategory.const ⦋1⦌ ⦋0⦌ 0
      have he := endSimplex_mem_endsSub (d := op ⦋1⦌) 0 (Z.map c.op b₀.2)
      refine Eq.trans (congrArg (g.app (op ⦋1⦌)) ?_)
        ((hgE (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 Δ[1])) _ he).trans (hk₀ _ _ _ he))
      exact Prod.ext rfl (Subtype.ext (Prod.ext (map_endSimplex c.op 0) rfl))
  have hlv : ∀ d (t : (Δ[1] : SSet.{u}).obj d) (y : (Δ[1] ⊗ Z : SSet.{u}).obj d)
      (hy : y ∈ A'.obj d), l.app d (t, y) = g.app d (t, ⟨y, hy⟩) :=
    fun d t y hy => by
      let v : (Δ[1] ⊗ (A' : SSet.{u}) : SSet.{u}).obj d := (t, ⟨y, hy⟩)
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hlA d) v
  let w' : Δ[1] ⊗ Z ⟶ D := HomInitial.endMap 1 _ ≫ l
  have hend : ∀ d (t : (Δ[1] : SSet.{u}).obj d) (z : Z.obj d) (hb : (t, z) ∈ A'.obj d),
      w'.app d (t, z) = g.app d (endSimplex d 1, ⟨(t, z), hb⟩) := fun d t z hb => by
    let y : (Δ[1] ⊗ (A' : SSet.{u}) : SSet.{u}).obj d := (endSimplex d 1, ⟨(t, z), hb⟩)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hlA d) y
  let ε' : Z ⊗ Δ[1] ⟶ D := lift (snd Z Δ[1]) (fst Z Δ[1]) ≫ w'
  have hs : ι₀ ≫ ε' = lift G' (snd D K) ≫ F := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
    refine (hend d (endSimplex d 0) z (Or.inl (endSimplex_mem_endsSub 0 z))).trans ?_
    refine ((hgE d _ _ (endSimplex_mem_endsSub 0 z)).trans (hk₀ d _ z _)).trans ?_
    exact congrArg (fun y => F.app d (y, (z : D.obj d × K.obj d).2))
      (ConcreteCategory.congr_hom (NatTrans.congr_app hH₁ d) z)
  have hf : ι₁ ≫ ε' = fst D K := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
    refine (hend d (endSimplex d 1) z (Or.inl (endSimplex_mem_endsSub 1 z))).trans ?_
    exact (hgE d _ _ (endSimplex_mem_endsSub 1 z)).trans (hk₁ d _ z _)
  refine ⟨ε', ⟨hs, hf, fun x => ?_⟩, ?_⟩
  · let f : C ⟶ D := memberAt F x.2
    let i : Fin 2 → (Δ[1] : SSet.{u}) _⦋0⦌ := fun j => stdSimplex.obj₀Equiv.symm j
    let q : Edge (X := (Δ[1] : SSet.{u})) (i 0) (i 1) :=
      Edge.mk (SSet.yonedaEquiv (𝟙 Δ[1])) (SSet.stdSimplex.ext _ _ fun j => by fin_cases j; rfl)
        (SSet.stdSimplex.ext _ _ fun j => by fin_cases j; rfl)
    have hfv : ∀ c : C _⦋0⦌, F.app _ (c, x.2) = f.app _ c := fun c =>
      (congrArg (fun y => F.app _ (c, y)) (const_app_zero x.2 c)).symm
    let m : Edge (G.app _ x) (G'.app _ x) := MapEdge.component H hH₀ hH₁ x
    let α : Edge (f.app _ (G.app _ x)) x.1 :=
      (MapEdge.component ε h.start h.finish x).ofEq (hfv _) rfl
    let β : Edge (f.app _ (G'.app _ x)) x.1 :=
      (MapEdge.component ε' hs hf x).ofEq (hfv _) rfl
    have hZ : ∀ z : Z _⦋0⦌, (Edge.id z).edge = Z.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z :=
      fun z => congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => Z.map φ.op z) (Subsingleton.elim _ _)
    have hI : ∀ j : Fin 2, (Edge.id (i j)).edge = endSimplex (op ⦋1⦌) j := fun j =>
      SSet.stdSimplex.ext _ _ fun _ => rfl
    let zx : Z _⦋1⦌ := Z.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x
    have hsq : (SSet.Truncated.mapHomotopyCategory ((truncation 2).map f)).map
          (HomotopyCategory.homMk m.toTruncated) ≫ HomotopyCategory.homMk β.toTruncated =
        HomotopyCategory.homMk α.toTruncated := by
      have hk : ∀ j : Fin 2,
          (Edge.id (X := (Δ[1] ⊗ Z : SSet.{u})) (i j, x)).edge = (endSimplex (op ⦋1⦌) j, zx) :=
        fun j => Prod.ext (hI j) (hZ x)
      refine (HoCat.square_congr (LocalizationExistence.homMk_square l q
        (LocalizationExistence.pairEdge q (Edge.id x))) ?_ ?_ ?_ ?_).trans
          ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id (V := (truncation 2).obj D) x.1)).trans
            (Category.comp_id _))
      · change l.app _ (q.edge, (Edge.id (X := (Δ[1] ⊗ Z : SSet.{u})) (i 0, x)).edge) = _
        rw [hk 0, hlv _ _ _ (Or.inl (endSimplex_mem_endsSub 0 zx))]
        refine ((hgE _ _ _ (endSimplex_mem_endsSub 0 zx)).trans (hk₀ _ _ _ _)).trans ?_
        exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => F.app _ (homotopyTrace H x, K.map φ.op x.2))
          (Subsingleton.elim _ _)
      · change l.app _ ((Edge.id (i 1)).edge, (q.edge, (Edge.id x).edge)) = ε'.app _ (zx, q.edge)
        rw [hI, hZ]
        rfl
      · change l.app _ ((Edge.id (i 0)).edge, (q.edge, (Edge.id x).edge)) = ε.app _ (zx, q.edge)
        rw [hI, hZ]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hl₀ (op ⦋1⦌))
          (show (Δ[1] : SSet.{u}) _⦋1⦌ × Z _⦋1⦌ from (q.edge, zx))
      · change l.app _ (q.edge, (Edge.id (X := (Δ[1] ⊗ Z : SSet.{u})) (i 1, x)).edge) = _
        rw [hk 1, hlv _ _ _ (Or.inl (endSimplex_mem_endsSub 1 zx))]
        refine ((hgE _ _ _ (endSimplex_mem_endsSub 1 zx)).trans (hk₁ _ _ _ _)).trans ?_
        exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => D.map φ.op x.1) (Subsingleton.elim _ _)
    have hα : IsHomUniversal f α :=
      IsTerminalArrow.isHomUniversal (hex x.2) α (h.terminal x)
    have hβ : IsHomUniversal f β := fun y => by
      have : IsIso (HomotopyCategory.homMk m.toTruncated) :=
        (SSet.isInvertibleEdge_iff_isIso_homMk m).1 (hinv x)
      let M := SSet.Truncated.mapHomotopyCategory ((truncation 2).map f)
      let n := HomotopyCategory.homMk m.toTruncated
      refine Eq.mpr (congrArg Function.Bijective (funext fun a => ?_))
        ((hα y).comp (Iso.homToEquiv (asIso n).symm).bijective)
      change M.map a ≫ _ = M.map (a ≫ inv n) ≫ HomotopyCategory.homMk α.toTruncated
      refine Eq.trans ?_ (congrArg (M.map (a ≫ inv n) ≫ ·) hsq)
      refine Eq.trans ?_ (Category.assoc _ _ _)
      refine congrArg (· ≫ HomotopyCategory.homMk β.toTruncated) ?_
      exact (congrArg M.map ((Category.assoc a (inv n) n).trans ((congrArg (a ≫ ·)
        (IsIso.inv_hom_id n)).trans (Category.comp_id a))).symm).trans (M.map_comp _ _)
    exact hβ.isTerminalArrow_of_hasTerminalArrows (hex x.2)
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ ?_)
    rintro ⟨⟨z, hz⟩, t⟩
    exact (hend d t z (Or.inr hz)).trans (hgP d _ _ hz)

end InfinityCat
