/-
Interchanges of double loops exist.
-/
import Canon.Lemmas.FurtherTheory.LoopCategory.GridPowers
import Canon.Lemmas.HigherFusion.GappedBoundary.LoopExchange

/-!
# Interchanges of double loops

Where grids of double loops are the families of their cells, any two objects have an interchange:
their rows with a unit can be composed in both orders, and the composites are isomorphic by the
unitors. This is so in a fold Segal space that is complete after the third direction.

* `FurtherNotions.LoopBraiding.HasCells`: grids are the families of their cells.
* `FurtherNotions.LoopBraiding.HasCells.exists_isInterchange`: then there are interchanges.
-/

universe u v w

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherFusion
  HigherCat.NUpleSimplicialSpace
open SimplexCategory (δ σ mkOfSucc)

noncomputable section

namespace FurtherNotions.LoopBraiding

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 3)} {x : X.Obj} {B : Type w} [Category.{v} B]

/-- Grids are the families of their cells. -/
def HasCells (x : X.Obj)
    (G : hoCat ((X.homSpace x x).homSpace (X.idHom x) (X.idHom x)) ⥤ B) : Prop :=
  ∀ a b : ℕ, (Functor.pi' fun p : Fin a × Fin b =>
    cellFunctor X x G (mkOfSucc p.1) (mkOfSucc p.2)).IsEquivalence

/-- The grids of a fold Segal space that is complete after the third direction are the families of
their cells. -/
theorem hasCells (hX : IsNFoldSegal X) (cX : ∀ i : Fin n, SatisfiesCSS X i.succ.succ.succ)
    (G : hoCat ((X.homSpace x x).homSpace (X.idHom x) (X.idHom x)) ⥤ B) [G.IsEquivalence] :
    HasCells x G :=
  FurtherTheory.LoopGrids.isEquivalence_gridCells_of_isNFoldSegal x hX cX G

theorem mkOfSucc_two_zero : mkOfSucc (0 : Fin 2) = δ 2 := by
  ext i; fin_cases i <;> rfl

theorem mkOfSucc_two_one : mkOfSucc (1 : Fin 2) = δ 0 := by
  ext i; fin_cases i <;> rfl

theorem mkOfSucc_one_zero : mkOfSucc (0 : Fin 1) = 𝟙 ⦋1⦌ := by
  ext i; fin_cases i <;> rfl

namespace HasCells

variable [MonoidalCategory B] {c : EndComparisons (X.homSpace x x) (X.idHom x) B}
  (h : HasCells x c.realize)

include h

/-- The rows of two cells are the pairs of their cells. -/
theorem isEquivalence_rowValues :
    ((c.rowValue (δ 2)).prod' (c.rowValue (δ 0))).IsEquivalence := by
  have := h 2 1
  have e := FurtherTheory.LoopGrids.isEquivalence_prod'_of_pi' (fun p : Fin 2 × Fin 1 =>
    cellFunctor X x c.realize (mkOfSucc p.1) (mkOfSucc p.2))
  rwa [mkOfSucc_two_zero, mkOfSucc_two_one, mkOfSucc_one_zero] at e

/-- Two rows are the rows of a grid. -/
theorem exists_rows (R S : hoCat (gridSpace X x ⦋2⦌ ⦋1⦌)) :
    ∃ T : hoCat (gridSpace X x ⦋2⦌ ⦋2⦌),
      Nonempty ((gridRow 0).obj T ≅ R) ∧ Nonempty ((gridRow 2).obj T ≅ S) := by
  have := h 2 2
  have := h.isEquivalence_rowValues
  let Φ := Functor.pi' fun p : Fin 2 × Fin 2 =>
    cellFunctor X x c.realize (mkOfSucc p.1) (mkOfSucc p.2)
  let d (p : Fin 2 × Fin 2) : B := (c.rowValue (mkOfSucc p.1)).obj (![S, R] p.2)
  let T := Φ.objPreimage d
  let e (p : Fin 2 × Fin 2) : (cellFunctor X x c.realize (mkOfSucc p.1) (mkOfSucc p.2)).obj T ≅
      d p := Pi.isoApp (Φ.objObjPreimageIso d) p
  have k (i : Fin 3) (j : Fin 2) (hi : mkOfSucc j = δ i) (Q) (hQ : ![S, R] j = Q) :
      Nonempty ((gridRow i).obj T ≅ Q) := by
    subst hQ
    have f (q : Fin 2) : Nonempty ((c.rowValue (mkOfSucc q)).obj ((gridRow i).obj T) ≅
        (c.rowValue (mkOfSucc q)).obj (![S, R] j)) :=
      ⟨(cellCompIso X x c.realize (𝟙 ⦋2⦌) (δ i) (Category.comp_id _) (Category.id_comp _) T).symm ≪≫
        eqToIso (by rw [hi]) ≪≫ e (q, j)⟩
    obtain ⟨f₂⟩ := f 0
    obtain ⟨f₀⟩ := f 1
    rw [mkOfSucc_two_zero] at f₂
    rw [mkOfSucc_two_one] at f₀
    exact ⟨((c.rowValue (δ 2)).prod' (c.rowValue (δ 0))).preimageIso (Iso.prod f₂ f₀)⟩
  exact ⟨T, k 0 1 mkOfSucc_two_one R rfl, k 2 0 mkOfSucc_two_zero S rfl⟩

/-- Every object is the value of a single cell. -/
theorem exists_cell (a : B) : ∃ f : hoCat (gridSpace X x ⦋1⦌ ⦋1⦌),
    Nonempty ((cellFunctor X x c.realize (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)).obj f ≅ a) := by
  have := h 1 1
  have e := Pi.isoApp ((Functor.pi' fun p : Fin 1 × Fin 1 =>
    cellFunctor X x c.realize (mkOfSucc p.1) (mkOfSucc p.2)).objObjPreimageIso fun _ => a) (0, 0)
  simp only [Functor.pi'_obj, mkOfSucc_one_zero] at e
  exact ⟨_, ⟨e⟩⟩

/-- A cell over a vertex along `x` is a unit. -/
theorem nonempty_unit_iso (Z : hoCat (gridSpace X x ⦋0⦌ ⦋1⦌)) :
    Nonempty ((cellFunctor X x c.realize (σ (0 : Fin 1)) (𝟙 ⦋1⦌)).obj Z ≅ 𝟙_ B) := by
  have := h 0 1
  let W : hoCat (gridSpace X x ⦋0⦌ ⦋0⦌) := hoCat.mk (idChain _ _ _)
  let Z₀ := (hoCat.map (gridMap X x (𝟙 ⦋0⦌) (σ (0 : Fin 1)))).obj W
  let i : Z ≅ Z₀ := (Functor.pi' fun p : Fin 0 × Fin 1 =>
    cellFunctor X x c.realize (mkOfSucc p.1) (mkOfSucc p.2)).preimageIso
      (Pi.isoMk fun p => p.1.elim0)
  exact ⟨(cellFunctor X x c.realize (σ (0 : Fin 1)) (𝟙 ⦋1⦌)).mapIso i ≪≫
    (cellCompIso X x c.realize (𝟙 ⦋0⦌) (σ (0 : Fin 1)) (Category.comp_id _) (Category.id_comp _)
      W).symm ≪≫ (c.unitIso.app ((hoCat.map (gridColumn X x (σ (0 : Fin 1)))).obj W)).symm⟩

/-- A cell put after an identity along `x`. -/
theorem exists_row_unit_left (a : B) :
    ∃ R, Nonempty ((c.rowValue (δ 2)).obj R ≅ 𝟙_ B) ∧ Nonempty ((c.rowValue (δ 1)).obj R ≅ a) := by
  obtain ⟨f, ⟨i⟩⟩ := h.exists_cell a
  obtain ⟨j⟩ := h.nonempty_unit_iso ((hoCat.map (gridMap X x (δ (1 : Fin 2)) (𝟙 ⦋1⦌))).obj f)
  refine ⟨(hoCat.map (gridMap X x (σ (0 : Fin 2)) (𝟙 ⦋1⦌))).obj f, ⟨?_⟩, ⟨?_⟩⟩
  · exact (cellCompIso X x c.realize _ _ (by ext i; fin_cases i <;> rfl) (Category.id_comp _)
      f).symm ≪≫ cellCompIso X x c.realize _ _ rfl (Category.id_comp _) f ≪≫ j
  · exact (cellCompIso X x c.realize _ _ (by ext i; fin_cases i <;> rfl) (Category.id_comp _)
      f).symm ≪≫ i

/-- A cell put before an identity along `x`. -/
theorem exists_row_unit_right (a : B) :
    ∃ R, Nonempty ((c.rowValue (δ 0)).obj R ≅ 𝟙_ B) ∧ Nonempty ((c.rowValue (δ 1)).obj R ≅ a) := by
  obtain ⟨f, ⟨i⟩⟩ := h.exists_cell a
  obtain ⟨j⟩ := h.nonempty_unit_iso ((hoCat.map (gridMap X x (δ (0 : Fin 2)) (𝟙 ⦋1⦌))).obj f)
  refine ⟨(hoCat.map (gridMap X x (σ (1 : Fin 2)) (𝟙 ⦋1⦌))).obj f, ⟨?_⟩, ⟨?_⟩⟩
  · exact (cellCompIso X x c.realize _ _ (by ext i; fin_cases i <;> rfl) (Category.id_comp _)
      f).symm ≪≫ cellCompIso X x c.realize _ _ rfl (Category.id_comp _) f ≪≫ j
  · exact (cellCompIso X x c.realize _ _ (by ext i; fin_cases i <;> rfl) (Category.id_comp _)
      f).symm ≪≫ i

/-- **Any two objects have an interchange.** -/
theorem exists_isInterchange (a b : B) : ∃ s : a ⊗ b ≅ b ⊗ a, c.IsInterchange s := by
  obtain ⟨R, ⟨u⟩, ⟨i⟩⟩ := h.exists_row_unit_left a
  obtain ⟨S, ⟨v⟩, ⟨j⟩⟩ := h.exists_row_unit_right b
  obtain ⟨T, ⟨r⟩, ⟨s⟩⟩ := h.exists_rows R S
  obtain ⟨T', ⟨s'⟩, ⟨r'⟩⟩ := h.exists_rows S R
  have := h.isEquivalence_rowValues
  let u' := (c.rowValue (δ 2)).mapIso r ≪≫ u
  let v' := (c.rowValue (δ 0)).mapIso s ≪≫ v
  let ρ := r ≪≫ r'.symm
  let σ := s ≪≫ s'.symm
  let t (q) (e : (c.rowValue q).obj ((gridRow 0).obj T) ⊗ (c.rowValue q).obj ((gridRow 2).obj T) ≅
      (c.rowValue q).obj ((gridRow 2).obj T) ⊗ (c.rowValue q).obj ((gridRow 0).obj T)) :
      (c.rowValue q).obj ((gridRow 1).obj T) ≅ (c.rowValue q).obj ((gridRow 1).obj T') :=
    (c.rowIso q T).symm ≪≫ e ≪≫ ((c.rowValue q).mapIso σ ⊗ᵢ (c.rowValue q).mapIso ρ) ≪≫
      c.rowIso q T'
  let P := (c.rowValue (δ 2)).prod' (c.rowValue (δ 0))
  let θ : (gridRow 1).obj T ≅ (gridRow 1).obj T' := P.preimageIso
    (Iso.prod (t _ (unitExchange u' _)) (t _ (unitExchange v' _).symm))
  have hθ : P.mapIso θ = Iso.prod (t _ (unitExchange u' _)) (t _ (unitExchange v' _).symm) :=
    Iso.ext (P.map_preimage _)
  have hi (q) (e) (h : (c.rowValue q).mapIso θ = t q e) : c.exchange q ρ σ θ = e := by
    ext; simp [EndComparisons.exchange, h, t, tensorHom_comp_tensorHom, ← Functor.map_comp]
  let f := (c.rowValue (δ 1)).mapIso r ≪≫ i
  let g := (c.rowValue (δ 1)).mapIso s ≪≫ j
  exact ⟨(f.symm ⊗ᵢ g.symm) ≪≫ c.exchange (δ 1) ρ σ θ ≪≫ (g ⊗ᵢ f), T, T', ρ, σ, θ, u', v', f, g,
    hi _ _ (Iso.ext (congrArg (fun k => k.hom.1) hθ)),
    hi _ _ (Iso.ext (congrArg (fun k => k.hom.2) hθ)), by ext; simp [tensorHom_comp_tensorHom_assoc]⟩

end HasCells

end FurtherNotions.LoopBraiding
