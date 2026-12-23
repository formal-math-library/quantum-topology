import Canon.Lemmas.HigherFusion.Ribbon.Clock
import Canon.Lemmas.HigherFusion.Ribbon.Regions.Simplices
import Canon.Lemmas.HigherFusion.Ribbon.SectionFamilies

/-!
# Homotopic framed maps act by homotopic maps

## Main definitions

* `HigherFusion.Region.Map.atTime H u`: a framed map in a path of framed maps.

## Main results

* `HigherFusion.Region.isFibreHomotopy_precomp`, `HigherFusion.Region.isFibreHomotopy_postcomp`
* `HigherFusion.Region.isFibreHomotopyEquivalence_precomp`,
  `HigherFusion.Region.isFibreHomotopyEquivalence_postcomp`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherBord Set
open scoped ContDiff

noncomputable section

namespace HigherFusion.Region

open ParameterSpace (simplex line)

variable {l p q : ℕ}

/-- The framed map at the time `u` of a path of framed maps. -/
def Map.atTime {P : ParameterSpace} {R K : Region P}
    (H : Map (P := P.prod line) (R.pull Prod.fst) (K.pull Prod.fst)) (u : ℝ) : Map R K :=
  H.pull (fun s => (s, u)) (P.contDiff_vec_retract.prodMk contDiff_const)

/-- The parameters of a family over a simplex, with the time of a simplex of the interval. -/
def clockParam (E : ParameterSpace) (θ : Fin (p + 1) →o Fin (l + 1)) (β : (Δ[1] : SSet.{0}) _⦋p⦌)
    (s : ((simplex p).prod E).Point) : ((simplex l).prod line).Point :=
  (overSimplex E θ s, clock β s.1)

/-- These parameters depend smoothly on those of a map. -/
theorem isSmooth_clockParam (E : ParameterSpace) (θ : Fin (p + 1) →o Fin (l + 1))
    (β : (Δ[1] : SSet.{0}) _⦋p⦌) : ParameterSpace.IsSmooth (clockParam E θ β) :=
  ContDiff.prodMk (isSmooth_overSimplex E θ) ((contDiff_clock β).comp contDiff_fst)

/-- These parameters are natural in operators. -/
theorem clockParam_comp (E : ParameterSpace) (θ : Fin (p + 1) →o Fin (l + 1))
    (β : (Δ[1] : SSet.{0}) _⦋p⦌) (α : Fin (q + 1) →o Fin (p + 1)) :
    clockParam E (θ.comp α) ((Δ[1] : SSet.{0}).map (SimplexCategory.mkHom α).op β) =
      clockParam E θ β ∘ mapParam E α :=
  funext fun s => Prod.ext (ExtSimplex.map_comp α θ s.1) (clock_map α β s.1)

variable {R R' : Region (simplex l)} {K K' : Region (simplex 0)} {E : ParameterSpace}

/-- A path of framed maps of the families acts on framed maps over a cylinder. -/
def precompPath (H : Map (P := (simplex l).prod line) (R'.pull Prod.fst) (R.pull Prod.fst)) :
    mapSSet R K E ⊗ Δ[1] ⟶ mapSSet R' K E where
  app L := TypeCat.ofHom fun z => MapSimplex.compLeft z.1
    (H.pull (clockParam E z.1.param z.2) (isSmooth_clockParam E _ _))
  naturality L L' f := by
    ext z : 3
    have h := congrFun (clockParam_comp E z.1.param z.2 f.unop.toOrderHom)
    refine (MapSimplex.compLeft_restrict f.unop.toOrderHom z.1 _ _ ?_ ?_ ?_).symm
    · exact Set.ext fun x => iff_of_eq (congrArg (fun s => (x.1, s) ∈ H.U) (h x.2))
    · exact fun x => congrArg (fun s => H.ψ (x.1, s)) (h x.2)
    · exact fun x => congrArg (fun s => H.frame (x.1, s)) (h x.2)

/-- A path of framed maps of the targets acts on framed maps over a cylinder. -/
def postcompPath (H : Map (P := (simplex 0).prod line) (K.pull Prod.fst) (K'.pull Prod.fst)) :
    mapSSet R K E ⊗ Δ[1] ⟶ mapSSet R K' E where
  app L := TypeCat.ofHom fun z => MapSimplex.compRight z.1
    (H.pull (clockParam E (OrderHom.const _ 0) z.2) (isSmooth_clockParam E _ _))
  naturality L L' f := by
    ext z : 3
    have h := congrFun (clockParam_comp E (OrderHom.const (Fin (L.unop.len + 1)) (0 : Fin 1)) z.2
      f.unop.toOrderHom)
    refine (MapSimplex.compRight_restrict f.unop.toOrderHom z.1 _ _ ?_ ?_ ?_).symm
    · exact Set.ext fun x => iff_of_eq (congrArg (fun s => (x.1, s) ∈ H.U) (h x.2))
    · exact fun x => congrArg (fun s => H.ψ (x.1, s)) (h x.2)
    · exact fun x => congrArg (fun s => H.frame (x.1, s)) (h x.2)

/-- Where the clock stands still a path of framed maps is one of its members. -/
theorem Map.pull_clockParam (H : Map (P := (simplex l).prod line) (R'.pull Prod.fst)
    (R.pull Prod.fst)) (θ : Fin (p + 1) →o Fin (l + 1)) {β : (Δ[1] : SSet.{0}) _⦋p⦌} {u : ℝ}
    (hβ : ∀ s, clock β s = u) :
    H.pull (clockParam E θ β) (isSmooth_clockParam E θ β) =
      (H.atTime u).pull (overSimplex E θ) (isSmooth_overSimplex E θ) := by
  have h : ∀ s, clockParam E θ β s = (overSimplex E θ s, u) := fun s => Prod.ext rfl (hβ s.1)
  refine Map.ext (Set.ext fun x => ?_) (funext fun x => ?_) (funext fun x => ?_)
  · exact iff_of_eq (congrArg (fun s => (x.1, s) ∈ H.U) (h x.2))
  · exact congrArg (fun s => H.ψ (x.1, s)) (h x.2)
  · exact congrArg (fun s => H.frame (x.1, s)) (h x.2)

/-- The ends of a path of framed maps of the families act by homotopic maps. -/
theorem isFibreHomotopy_precomp
    (H : Map (P := (simplex l).prod line) (R'.pull Prod.fst) (R.pull Prod.fst)) :
    IsFibreHomotopy (mapProj R K E) (mapProj R' K E) (precomp (H.atTime 0))
      (precomp (H.atTime 1)) := by
  refine ⟨precompPath H, rfl, ?_, ?_⟩ <;> ext L a : 5
  · exact congrArg (MapSimplex.compLeft a) (H.pull_clockParam a.param clock_const_zero)
  · exact congrArg (MapSimplex.compLeft a) (H.pull_clockParam a.param clock_const_one)

/-- The ends of a path of framed maps of the targets act by homotopic maps. -/
theorem isFibreHomotopy_postcomp
    (H : Map (P := (simplex 0).prod line) (K.pull Prod.fst) (K'.pull Prod.fst)) :
    IsFibreHomotopy (mapProj R K E) (mapProj R K' E) (postcomp (H.atTime 0))
      (postcomp (H.atTime 1)) := by
  refine ⟨postcompPath H, rfl, ?_, ?_⟩ <;> ext L a : 5
  · exact congrArg (MapSimplex.compRight a) (H.pull_clockParam _ clock_const_zero)
  · exact congrArg (MapSimplex.compRight a) (H.pull_clockParam _ clock_const_one)

/-- Framed maps of the families that are inverse to each other up to paths of framed maps act by
homotopy equivalences. -/
theorem isFibreHomotopyEquivalence_precomp {A : Map R' R} {B : Map R R'}
    {H : Map (P := (simplex l).prod line) (R.pull Prod.fst) (R.pull Prod.fst)}
    {H' : Map (P := (simplex l).prod line) (R'.pull Prod.fst) (R'.pull Prod.fst)}
    (h₀ : H.atTime 0 = Map.id R) (h₁ : H.atTime 1 = B.comp A) (h₀' : H'.atTime 0 = Map.id R')
    (h₁' : H'.atTime 1 = A.comp B) :
    IsFibreHomotopyEquivalence (mapProj R K E) (mapProj R' K E) (precomp A) := by
  refine ⟨rfl, precomp B, rfl, .symm _ _ (.rel _ _ ?_), .symm _ _ (.rel _ _ ?_)⟩
  · rw [← precomp_comp, ← precomp_id, ← h₀, ← h₁]
    exact isFibreHomotopy_precomp H
  · rw [← precomp_comp, ← precomp_id, ← h₀', ← h₁']
    exact isFibreHomotopy_precomp H'

/-- Framed maps of the targets that are inverse to each other up to paths of framed maps act by
homotopy equivalences. -/
theorem isFibreHomotopyEquivalence_postcomp {A : Map K K'} {B : Map K' K}
    {H : Map (P := (simplex 0).prod line) (K.pull Prod.fst) (K.pull Prod.fst)}
    {H' : Map (P := (simplex 0).prod line) (K'.pull Prod.fst) (K'.pull Prod.fst)}
    (h₀ : H.atTime 0 = Map.id K) (h₁ : H.atTime 1 = A.comp B) (h₀' : H'.atTime 0 = Map.id K')
    (h₁' : H'.atTime 1 = B.comp A) :
    IsFibreHomotopyEquivalence (mapProj R K E) (mapProj R K' E) (postcomp A) := by
  refine ⟨rfl, postcomp B, rfl, .symm _ _ (.rel _ _ ?_), .symm _ _ (.rel _ _ ?_)⟩
  · rw [← postcomp_comp, ← postcomp_id, ← h₀, ← h₁]
    exact isFibreHomotopy_postcomp H
  · rw [← postcomp_comp, ← postcomp_id, ← h₀', ← h₁']
    exact isFibreHomotopy_postcomp H'

/-- Where `i` and `c` are inverse to each other up to a path on one side, conjugation by them is
compatible with composition up to homotopy. -/
theorem fibreHomotopic_conj {K₁ K₁' : Region (simplex 0)} {i : Map K₁ K} {c : Map K K₁}
    {H : Map (P := (simplex 0).prod line) (K.pull Prod.fst) (K.pull Prod.fst)}
    (h₀ : H.atTime 0 = Map.id K) (h₁ : H.atTime 1 = c.comp i) (A : Map R' R) (b : Map K K')
    (c' : Map K' K₁') :
    FibreHomotopic (mapProj R K E) (mapProj R' K₁' E) (postcomp b ≫ precomp A ≫ postcomp c')
      ((precomp A ≫ postcomp c) ≫ postcomp (i.comp (b.comp c'))) := by
  have h := isFibreHomotopy_postcomp (R := R') (E := E) H
  rw [h₀, h₁, postcomp_id] at h
  have h' := (FibreHomotopic.postcomp (π'' := mapProj R' K₁' E) (.rel _ _ h)
    (postcomp b ≫ postcomp c') rfl).precomp (π := mapProj R K E) (precomp A) rfl
  rw [Category.id_comp, ← Category.assoc, precomp_postcomp] at h'
  simp only [postcomp_comp, Category.assoc] at h' ⊢
  exact h'

end HigherFusion.Region

end
