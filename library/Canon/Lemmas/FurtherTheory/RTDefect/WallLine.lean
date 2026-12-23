/-
A wall as a line at which nothing happens.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.RegionLine
import Canon.Lemmas.FurtherTheory.RTDefect.StrandObjects
import Canon.Lemmas.FurtherNotions.RTDefect.LineMultimodule
import Canon.Lemmas.FurtherNotions.RTDefect.RegularPair

/-!
# Lines at which nothing happens to a wall

Any curve in a wall is a line at which the wall meets itself.  Its label is the algebra of the wall
as a bimodule over itself.

## Main results

* `FurtherTheory.RTDefect.exists_line_of_wall`: the strand of a wall is that of this line.
-/

open CategoryTheory MonoidalCategory TensorCat MonObj DefectTQFT.RTDefect

noncomputable section

universe v

namespace FurtherTheory.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

attribute [local instance] regionPivotal

/-- The action of a wall on a multimodule. -/
def wallAct {n : ℕ} {S : Finset ι} {h : IsRibbon (regionProduct E S).twist}
    {list : Fin n → WallAmong P S × ℤˣ} (M : WallMultimodule S h list) (i : Fin n) :
    ((list i).1.mon E).X ⊗ M.obj ⟶ M.obj :=
  eqToHom (by simp only [signedAlgebra]; split <;> rfl) ≫ (M.act i rfl).smul

/-- Morphisms that respect actions compose. -/
theorem comp_intertwines {B : Type*} [Category* B] [MonoidalCategory B] {A X Y Z : B}
    {a : A ⊗ X ⟶ X} {b : A ⊗ Y ⟶ Y} {c : A ⊗ Z ⟶ Z} {f : X ⟶ Y} {g : Y ⟶ Z} (h : a ≫ f = A ◁ f ≫ b)
    (h' : b ≫ g = A ◁ g ≫ c) : a ≫ f ≫ g = A ◁ (f ≫ g) ≫ c := by
  rw [reassoc_of% h, h', MonoidalCategory.whiskerLeft_comp_assoc]

/-- The strand of a line whose different regions form the set `S`. -/
theorem exists_strand_on {n : ℕ} (region : Fin (n + 1) → ι) (h0 : region (Fin.last n) = region 0)
    {S : Finset ι} (hS : loopRegions region = S) (list : Fin n → WallAmong P S × ℤˣ)
    (hs : ∀ i, (list i).1.1.source = region (if (list i).2 = 1 then i.castSucc else i.succ))
    (ht : ∀ i, (list i).1.1.target = region (if (list i).2 = 1 then i.succ else i.castSucc))
    (h : IsRibbon (regionProduct E S).twist) (M : WallMultimodule S h list)
    {N : (regionProduct E S).carrier} (φ : M.obj ≅ N)
    (a : ∀ i, ((list i).1.mon E).X ⊗ N ⟶ N)
    (ha : ∀ i, wallAct M i ≫ φ.hom = _ ◁ φ.hom ≫ a i) :
    ∃ (x : LineLabel P E) (hx : loopRegions x.region ⊆ S)
      (e : StrandLabel.obj (.inl ⟨x, hx⟩) ≅ N), x.size = n ∧
        List.ofFn (fun i => (⟨(list i).1, (list i).2, a i⟩ : WallAction P E N)) =
          (StrandLabel.actions (.inl ⟨x, hx⟩)).map fun w =>
            ⟨w.1, w.2.1, (w.1.mon E).X ◁ e.inv ≫ w.2.2 ≫ e.hom⟩ := by
  subst hS
  let x : LineLabel P E :=
    ⟨n, region, h0, fun i => (list i).1, fun i => (list i).2, hs, ht, h, M⟩
  obtain ⟨e, he⟩ := FurtherNotions.RTDefect.exists_iso_lineMultimodule_self x
  refine ⟨x, subset_rfl, e ≪≫ φ, rfl, ?_⟩
  rw [StrandLabel.actions, List.map_ofFn]
  refine congrArg List.ofFn (funext fun i =>
    congrArg (fun z => (⟨(list i).1, (list i).2, z⟩ : WallAction P E N)) ?_)
  exact ((congrArg (_ ≫ ·) (comp_intertwines (he i) (ha i))).trans
    (whiskerLeft_inv_hom_assoc _ (e ≪≫ φ) _)).symm

/-- The algebra of a wall as a bimodule over itself. -/
theorem exists_regular {S : Finset ι} (h : IsRibbon (regionProduct E S).twist) (w : WallAmong P S) :
    ∃ (M : WallMultimodule (E := E) S h ![(w, 1), (w, -1)]) (φ : M.obj ≅ (w.mon E).X),
      wallAct M 0 ≫ φ.hom = _ ◁ φ.hom ≫ μ ∧
        wallAct M 1 ≫ φ.hom = _ ◁ φ.hom ≫ (β_ _ _).hom ≫ μ := by
  let A := (w.mon E).X
  have h₁ (f : A ⊗ A ⟶ A) : (𝟙 (A ⊗ A) ≫ f) ≫ 𝟙 A = A ◁ 𝟙 A ≫ f := by simp
  exact ⟨FurtherNotions.RTDefect.regularPair w, Iso.refl _, h₁ μ[A], h₁ ((β_ A A).hom ≫ μ[A])⟩

/-- At the second end the opposite algebra acts after a crossing. -/
theorem regularAct_neg {B : LinearRibbonCat k} (A : Mon B.Obj) :
    regularAct B.twist false (-1) A = (β_ A.X A.X).hom ≫ μ := by
  simp [regularAct, strandCrossing]

/-- Before a turn the algebra acts on itself as at the first end of a wall. -/
theorem regularAct_comp_twist {B : LinearRibbonCat k} (A : Mon B.Obj) :
    ((β_ A.X A.X).hom ≫ μ[A.X]) ≫ B.twist.inv.app A.X =
        A.X ◁ B.twist.inv.app A.X ≫ regularAct B.twist true (-1) A ∧
      turnedAction B μ[A.X] ≫ B.twist.inv.app A.X = A.X ◁ B.twist.inv.app A.X ≫ μ[A.X] := by
  have key {a b : A.X ⊗ A.X ⟶ A.X} (hab : turnedAction B a = b) :
      b ≫ B.twist.inv.app A.X = A.X ◁ B.twist.inv.app A.X ≫ a := by
    rw [← hab, turnedAction_eq_conj]
    simp
  refine ⟨key ?_, key rfl⟩
  rw [regularAct, if_neg (by decide), if_pos rfl, strandCrossing, if_pos rfl, turnedAction]
  simp

/-- The strand of a wall on the sphere around a point of it is that of a line at which nothing
happens to the wall. -/
theorem exists_line_of_wall {S : Finset ι} (w : WallAmong P S)
    (hS : ∀ i, i ∈ S ↔ i = w.1.source ∨ i = w.1.target) (h : IsRibbon (regionProduct E S).twist)
    (s : ℤˣ) :
    ∃ (x : LineLabel P E) (hx : loopRegions x.region ⊆ S)
      (e : StrandLabel.obj (.inl ⟨x, hx⟩) ≅ (w.mon E).X), x.size = 2 ∧
        StrandLabel.actions (.inr (w, s)) = (StrandLabel.actions (.inl ⟨x, hx⟩)).map fun w =>
          ⟨w.1, w.2.1, (w.1.mon E).X ◁ e.inv ≫ w.2.2 ≫ e.hom⟩ := by
  classical
  have hR (r : Bool → ι) (hr : ∀ i, i ∈ S ↔ i = r true ∨ i = r false) :
      loopRegions ![r true, r false, r true] = S := by
    ext i
    rw [hr, Finset.mem_image]
    constructor
    · rintro ⟨a, -, rfl⟩
      fin_cases a <;> simp
    · rintro (rfl | rfl)
      exacts [⟨0, Finset.mem_univ _, rfl⟩, ⟨1, Finset.mem_univ _, rfl⟩]
  obtain ⟨N, ψ, h₀, h₁⟩ := exists_regular h w
  rcases Int.units_eq_one_or s with rfl | rfl
  · obtain ⟨k₀, k₁⟩ := regularAct_comp_twist (B := regionRibbon E S h) (w.mon E)
    exact exists_strand_on ![w.1.target, w.1.source, w.1.target] rfl
      (hR (fun b => if b then w.1.target else w.1.source) fun i => (hS i).trans or_comm)
      (fun i => ![(w, 1), (w, -1)] (finRotate 2 i))
      (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl) h N.shift
      (ψ ≪≫ ((regionProduct E S).twist.app _).symm)
      (fun i => match i with
        | 0 => regularAct (regionProduct E S).twist true (-1) _
        | 1 => regularAct (regionProduct E S).twist false 1 _) fun i => match i with
          | 0 => comp_intertwines h₁ k₀
          | 1 => comp_intertwines ((congrArg (· ≫ ψ.hom) ((Category.id_comp _).trans
              (congrArg (turnedAction (regionRibbon E S h)) (Category.id_comp _).symm))).trans
                (turnedAction_comp (B := regionRibbon E S h) _ _ _ h₀)) k₁
  · exact exists_strand_on ![w.1.source, w.1.target, w.1.source] rfl
      (hR (fun b => if b then w.1.source else w.1.target) hS) ![(w, 1), (w, -1)]
      (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl) h N ψ
      (fun i => match i with
        | 0 => regularAct (regionProduct E S).twist true 1 _
        | 1 => regularAct (regionProduct E S).twist false (-1) _) fun i => match i with
          | 0 => h₀.trans (congrArg (_ ≫ ·) (if_pos rfl).symm)
          | 1 => h₁.trans (congrArg (_ ≫ ·) (regularAct_neg (B := regionRibbon E S h) _).symm)

end FurtherTheory.RTDefect

end
