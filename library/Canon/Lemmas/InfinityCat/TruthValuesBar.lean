/-
The bar construction of a truth value.
-/
import Canon.Lemmas.InfinityCat.ActiveArrows
import Canon.Lemmas.InfinityCat.TruthValuesDelta
import Canon.Lemmas.InfinityCat.TruthValuesPushforward

/-!
# The bar construction of a truth value

In a pullback of the symmetric monoidal infinity-category of truth values along the nerve of the
cut functor on the opposite of `Δ`, a truth value `P` is an algebra over the cellular objects
over `[2]`, a pair of bimodules over itself, by the constant section at `P`.  Its two-sided bar
construction has an active pushforward to the underlying infinity-category, the simplicial
object that is constant at `P`, and every colimit of this simplicial object has the truth
value `P`.

## Main results

* `InfinityCat.PropFam.exists_bar_constAlg`: the active pushforward of the bar construction of
  the constant section at `P`.
* `InfinityCat.PropFam.fibreVal_iff_of_isColimitCocone`: the truth value of a colimit of a
  simplicial object with constant truth values.
* `InfinityCat.PropFam.exists_bar_boxAlg`, `InfinityCat.PropFam.fibreVal_iff_of_bar_boxAlg`: the
  active pushforwards of the bar construction of the pair of bimodules given by a monotone
  predicate on the boxes of `[2]` take the disjunction of the two bimodules as truth value.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

namespace PropFam

variable {C : SSet.{u}} {t : C ⟶ nerve PropFam.{u}} {p : C ⟶ NDelta.{u} 1}
  (sq : IsPullback t p proj.{u} (NDelta.cut.{u} 1))

/-- The cocone of active morphisms from `[1]` to the values `[a + 2]` of the two-sided bar
construction. -/
def barEnds : DeltaN.bar.{u}.op ⋙ ((DeltaN.cellular.{u} DeltaN.two).ι ⋙ Over.forget _).op ⟶
    (Functor.const _).obj (op (DeltaN.corolla.{u} 1)) where
  app X := (ActArrow.ends X.unop).op
  naturality _ _ f := (congrArg Quiver.Hom.op (ActArrow.ends_comp f.unop)).trans
    (Category.comp_id _).symm

/-- The truth value `P` as a pair of bimodules over itself: the constant section at `P` is an
algebra over the cellular objects over `[2]`, and its two-sided bar construction has an active
pushforward to the underlying infinity-category, a simplicial object all of whose values are
the truth value `P`. -/
theorem exists_bar_constAlg (P : Prop) :
    ∃ (d : NDelta.{u} 1 ⟶ (deltaUnderlying 1 p : SSet.{u})) (G : NDelta.{u} 1 ⊗ Δ[1] ⟶ C),
      IsDeltaAlg (NDelta.cellOverProj DeltaN.two) p
        (NDelta.cellOverProj DeltaN.two ≫ constAlg sq P) ∧
      IsActivePushforward p G ∧
      ι₀ ≫ G = NDelta.bar ≫ NDelta.cellOverProj DeltaN.two ≫ constAlg sq P ∧
      ι₁ ≫ G = d ≫ (deltaUnderlying 1 p).ι ∧
      ∀ k, fibreVal t (op (DeltaN.corolla 1)) (d.app _ k) ↔ P := by
  have h₀ : ((DeltaN.cut.{u} 1).obj (op (DeltaN.corolla 1))).card = 1 :=
    DeltaN.numCells_corolla.{u} 1
  obtain ⟨G, hG, hG₀, hG₁⟩ := exists_isActivePushforward_constAlg sq P _ barEnds.{u}
    (fun _ _ => ⟨rfl, rfl⟩) (fun X => by
      change 0 < ∏ k : Fin 1, _
      rw [Fin.prod_univ_one]
      exact Nat.succ_pos _)
  refine ⟨const (fibreVertex (Φ := DeltaN.cut 1) sq (op (DeltaN.corolla 1)) fun _ => P), G,
    isDeltaAlg_comp_constAlg sq _ P, hG,
    hG₀.trans (Category.assoc (nerveMap DeltaN.bar.{u}.op)
      (nerveMap ((DeltaN.cellular.{u} DeltaN.two).ι ⋙ Over.forget _).op) (constAlg sq P)),
    hG₁.trans (const_comp (fibreVertex (Φ := DeltaN.cut 1) sq (op (DeltaN.corolla 1)) fun _ => P)
      (deltaUnderlying 1 p).ι).symm, fun k => ?_⟩
  refine (iff_of_eq (congrArg (fibreVal t (op (DeltaN.corolla 1))) (const_app_vertex _ k))).trans
    ((fibreVal_fibreVertex (Φ := DeltaN.cut 1) sq _ _).trans
      ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨0, by rw [h₀]; exact Nat.one_pos⟩, h⟩⟩)

include sq in
/-- A colimit of a simplicial object of the underlying infinity-category all of whose values
are the truth value `P` has the truth value `P`. -/
theorem fibreVal_iff_of_isColimitCocone {P : Prop}
    {d : NDelta.{u} 1 ⟶ (deltaUnderlying 1 p : SSet.{u})}
    (hd : ∀ k, fibreVal t (op (DeltaN.corolla 1)) (d.app _ k) ↔ P)
    {h : NDelta.{u} 1 ⊗ Δ[1] ⟶ (deltaUnderlying 1 p : SSet.{u})}
    {x : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌} (hh : ι₀ ≫ h = d) (hcol : IsColimitCocone h x) :
    fibreVal t (op (DeltaN.corolla 1)) x ↔ P := by
  have hthin : IsThin (deltaUnderlying 1 p : SSet.{u}) (fibreVal t (op (DeltaN.corolla 1)))
      fun _ => True :=
    isThin_fibre (Φ := DeltaN.cut 1) sq (op (DeltaN.corolla 1)) (DeltaN.numCells_corolla.{u} 1)
  exact ((hthin.exists_isColimitCocone_iff d x).1 ⟨h, hh, hcol⟩).trans
    ⟨fun ⟨k, hk⟩ => (hd k).1 hk, fun hP => ⟨NDelta.corolla 1, (hd _).2 hP⟩⟩

/-! ### The bar construction of a predicate on boxes -/

section Box

variable {Pval : (DeltaN.corolla.{u} 1 ⟶ DeltaN.of DeltaN.two) → Prop}
  (hmono : ∀ ξ ξ', DeltaN.BoxLE ξ ξ' → Pval ξ → Pval ξ')

include hmono in
/-- A monotone predicate on the boxes of `[2]` holds at a cell of the value `[a + 2] ⟶ [2]` of
the two-sided bar construction exactly when it holds at one of the two cells of `[2]`: the
first cell of `[a + 2]` lies over the cell `{0, 1}`, the last over the cell `{1, 2}`, and the
box of every cell is contained in one of the two. -/
theorem exists_boxFam_bar_iff (X : (DeltaN.{u} 1)ᵒᵖ) :
    (∃ a, boxFam DeltaN.two Pval
      ((DeltaN.bar.{u}.op ⋙ (DeltaN.cellular.{u} DeltaN.two).ι.op).obj X) a) ↔
      Pval (DeltaN.cellHom.{u} DeltaN.two fun _ => 0) ∨
        Pval (DeltaN.cellHom.{u} DeltaN.two fun _ => 1) := by
  have hlo : ∀ c : DeltaN.Cell (fun _ : Fin 1 => ⦋(X.unop.shape 0).len + 2⦌),
      ((DeltaN.cellHom.{u} _ c ≫ (DeltaN.barOverObj X.unop).hom) 0).toOrderHom 0 =
        DeltaN.barCellFun (X.unop.shape 0).len (c 0).castSucc := fun c =>
    congrArg (DeltaN.barCellFun (X.unop.shape 0).len)
      (SimplexCategory.mkOfSucc_homToOrderHom_zero (c 0))
  have hhi : ∀ c : DeltaN.Cell (fun _ : Fin 1 => ⦋(X.unop.shape 0).len + 2⦌),
      ((DeltaN.cellHom.{u} _ c ≫ (DeltaN.barOverObj X.unop).hom) 0).toOrderHom 1 =
        DeltaN.barCellFun (X.unop.shape 0).len (c 0).succ := fun c =>
    congrArg (DeltaN.barCellFun (X.unop.shape 0).len)
      (SimplexCategory.mkOfSucc_homToOrderHom_one (c 0))
  have h0 : ∀ i : Fin 2, ((DeltaN.cellHom.{u} DeltaN.two fun _ => i) 0).toOrderHom 0 =
      i.castSucc := fun i => SimplexCategory.mkOfSucc_homToOrderHom_zero i
  have h1 : ∀ i : Fin 2, ((DeltaN.cellHom.{u} DeltaN.two fun _ => i) 0).toOrderHom 1 =
      i.succ := fun i => SimplexCategory.mkOfSucc_homToOrderHom_one i
  have hfam : ∀ c : DeltaN.Cell (fun _ : Fin 1 => ⦋(X.unop.shape 0).len + 2⦌),
      boxFam DeltaN.two Pval ((DeltaN.bar.{u}.op ⋙ (DeltaN.cellular.{u} DeltaN.two).ι.op).obj X)
        (DeltaN.cellEquiv _ c) ↔
        Pval (DeltaN.cellHom.{u} _ c ≫ (DeltaN.barOverObj X.unop).hom) := fun c =>
    iff_of_eq (congrArg (fun c' => Pval (DeltaN.cellHom.{u} _ c' ≫ (DeltaN.barOverObj X.unop).hom))
      (Equiv.symm_apply_apply _ c))
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv _).surjective a
    have ha := (hfam c).1 ha
    have hcell := DeltaN.isCellularMap_barCell (X.unop.shape 0) (c 0)
    have key : ∀ x y : Fin 3, (y : ℕ) ≤ (x : ℕ) + 1 → y ≤ 1 ∨ (1 ≤ x ∧ y ≤ 2) := by decide
    rcases key _ _ hcell with h | ⟨h, h'⟩
    · refine Or.inl (hmono _ _ (fun k => ?_) ha)
      obtain rfl : k = 0 := Subsingleton.elim _ _
      exact ⟨(h0 0).le.trans (Fin.zero_le _), ((hhi c).le.trans h).trans (h1 0).ge⟩
    · refine Or.inr (hmono _ _ (fun k => ?_) ha)
      obtain rfl : k = 0 := Subsingleton.elim _ _
      exact ⟨(h0 1).le.trans (h.trans (hlo c).ge), ((hhi c).le.trans h').trans (h1 1).ge⟩
  · rintro (h | h)
    · refine ⟨_, (hfam fun _ => (0 : Fin ((X.unop.shape 0).len + 2))).2
        (hmono _ _ (fun k => ?_) h)⟩
      obtain rfl : k = 0 := Subsingleton.elim _ _
      exact ⟨((hlo _).trans (DeltaN.barCellFun_zero _)).le.trans (Fin.zero_le _),
        (h1 0).le.trans ((DeltaN.barCellFun_mid (X.unop.shape 0).len 0).symm.trans
          (hhi fun _ => (0 : Fin ((X.unop.shape 0).len + 2))).symm).le⟩
    · refine ⟨_, (hfam fun _ => Fin.last ((X.unop.shape 0).len + 1)).2
        (hmono _ _ (fun k => ?_) h)⟩
      obtain rfl : k = 0 := Subsingleton.elim _ _
      have e : (Fin.last ((X.unop.shape 0).len + 1)).castSucc =
          (Fin.last (X.unop.shape 0).len).castSucc.succ := by
        rw [Fin.succ_castSucc, Fin.succ_last]
      exact ⟨((hlo _).trans ((congrArg (DeltaN.barCellFun (X.unop.shape 0).len) e).trans
          (DeltaN.barCellFun_mid (X.unop.shape 0).len _))).le.trans (h0 1).ge,
        (h1 1).le.trans ((DeltaN.barCellFun_last (X.unop.shape 0).len).symm.trans
          (hhi fun _ => Fin.last ((X.unop.shape 0).len + 1)).symm).le⟩

/-- The algebra of a monotone predicate on the boxes of `[2]`, restricted to the cellular
objects over `[2]`, is a pair of bimodules over a common algebra, and its two-sided bar
construction has an active pushforward to the underlying infinity-category. -/
theorem exists_bar_boxAlg :
    ∃ (d : NDelta.{u} 1 ⟶ (deltaUnderlying 1 p : SSet.{u})) (G : NDelta.{u} 1 ⊗ Δ[1] ⟶ C),
      IsDeltaAlg (NDelta.cellOverProj DeltaN.two) p
        (nerveMap (DeltaN.cellular.{u} DeltaN.two).ι.op ≫ boxAlg sq DeltaN.two Pval hmono) ∧
      IsActivePushforward p G ∧
      ι₀ ≫ G = NDelta.bar ≫ nerveMap (DeltaN.cellular.{u} DeltaN.two).ι.op ≫
        boxAlg sq DeltaN.two Pval hmono ∧
      ι₁ ≫ G = d ≫ (deltaUnderlying 1 p).ι := by
  obtain ⟨G, hG, hG₀, hG₁⟩ := exists_isActivePushforward_boxAlg sq hmono
    (DeltaN.bar.{u}.op ⋙ (DeltaN.cellular.{u} DeltaN.two).ι.op) barEnds.{u}
    (fun _ _ => ⟨rfl, rfl⟩) _ (fun X => (exists_boxFam_bar_iff hmono X).symm)
  exact ⟨const (fibreVertex (Φ := DeltaN.cut 1) sq (op (DeltaN.corolla 1)) fun _ => _), G,
    isDeltaAlg_nerveMap_comp_boxAlg sq hmono _, hG,
    hG₀.trans (Category.assoc (nerveMap DeltaN.bar.{u}.op)
      (nerveMap (DeltaN.cellular.{u} DeltaN.two).ι.op) (boxAlg sq DeltaN.two Pval hmono)),
    hG₁.trans (const_comp (fibreVertex (Φ := DeltaN.cut 1) sq (op (DeltaN.corolla 1)) fun _ => _)
      (deltaUnderlying 1 p).ι).symm⟩

/-- Every active pushforward of the two-sided bar construction of the algebra of a monotone
predicate on the boxes of `[2]` to the underlying infinity-category takes, at every vertex,
the disjunction of the values of the predicate at the two cells of `[2]` as truth value: the
plain tensor product of the two bimodules. -/
theorem fibreVal_iff_of_bar_boxAlg {d : NDelta.{u} 1 ⟶ (deltaUnderlying 1 p : SSet.{u})}
    {G : NDelta.{u} 1 ⊗ Δ[1] ⟶ C} (hG : IsActivePushforward p G)
    (h₀ : ι₀ ≫ G = NDelta.bar ≫ nerveMap (DeltaN.cellular.{u} DeltaN.two).ι.op ≫
      boxAlg sq DeltaN.two Pval hmono)
    (h₁ : ι₁ ≫ G = d ≫ (deltaUnderlying 1 p).ι) (k : (NDelta.{u} 1) _⦋0⦌) :
    fibreVal t (op (DeltaN.corolla 1)) (d.app _ k) ↔
      Pval (DeltaN.cellHom.{u} DeltaN.two fun _ => 0) ∨
        Pval (DeltaN.cellHom.{u} DeltaN.two fun _ => 1) := by
  obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective k
  refine (fibreVal_iff_of_isActivePushforward sq hG h₁ _ (boxFam DeltaN.two Pval
    ((DeltaN.bar.{u}.op ⋙ (DeltaN.cellular.{u} DeltaN.two).ι.op).obj X)) ?_).trans
    (exists_boxFam_bar_iff hmono X)
  exact (congrArg (fun φ => φ.app (op ⦋0⦌) (ComposableArrows.mk₀ X)) h₀).trans
    ((congrArg ((boxAlg sq DeltaN.two Pval hmono).app _)
      (nerveMap_app_mk₀ (DeltaN.bar.{u}.op ⋙ (DeltaN.cellular.{u} DeltaN.two).ι.op) X)).trans
      (pullMap_app_mk₀ (Φ := DeltaN.cut 1) sq _ _ _ _))

end Box

end PropFam

end InfinityCat
