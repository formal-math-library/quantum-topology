/-
Systems of orientations of two diagrams whose discs correspond.
-/
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.StabilisationMatched

/-!
# Partners of all systems of orientations

Let the classes of discs of two diagrams correspond.  With one pair of systems of orientations,
every system of the one diagram has a partner on the other with the ratios of the pair.  Where the
pair gives corresponding discs off the basepoints the same signs, partners have the same signed
counts off the basepoints (Ozsváth and Szabó, *Holomorphic disks and topological invariants for
closed three-manifolds*, p.40).

## Main definitions and results

* `FurtherProofs.ContactClass.HaveEqualRatios`: pairs of systems with equal ratios.
* `FurtherProofs.ContactClass.exists_haveEqualRatios_left`,
  `FurtherProofs.ContactClass.exists_haveEqualRatios_right`: the partners.
* `FurtherProofs.ContactClass.HaveEqualRatios.tamedCount_eq`: their signed counts.
-/

open Set FloerAnalysis FloerAnalysis.Degeneration FloerAnalysis.FlavourLevels
open FloerAnalysis.Orientation (HasSignRatio)
open HeegaardFloer HeegaardFloer.SignedStages FloerTheory.HFInvariance

noncomputable section

namespace FurtherProofs.ContactClass

variable {D D' : PointedDiagram}

/-- The systems of orientations `õ` and `o` of one diagram and `õ'` and `o'` of another *have equal
ratios* over the classes whose domains agree on `U` along the map `h` of the surfaces, up to a
constant. -/
def HaveEqualRatios (e : D.Generator ≃ D'.Generator) (h : D.Surface → D'.Surface)
    (U : Set D.Surface) (o õ : TamedOrientations D) (o' õ' : TamedOrientations D') : Prop :=
  ∀ (x y : D.Generator) (φ : Cls D.lower D.upper x y) (ψ : Cls D'.lower D'.upper (e x) (e y))
    (F : D.Surface → ℤ) (G : D'.Surface → ℤ) (c : ℤ),
    FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ F →
    FloerAnalysis.IsDomain (range ∘ D'.lower) (range ∘ D'.upper) ψ G →
    (∀ p ∈ U, G (h p) = F p + c) →
      ∃ ε, HasSignRatio (x := x) (y := y) o õ φ ε ∧ HasSignRatio (x := e x) (y := e y) o' õ' ψ ε

variable {e : D.Generator ≃ D'.Generator} {h : D.Surface → D'.Surface} {U : Set D.Surface}

/-- **Partners on the second diagram**, where its classes have partners on the first. -/
theorem exists_haveEqualRatios_right (hU : IsRegionMap h U)
    (hback : ∀ (x y : D.Generator) (ψ : Cls D'.lower D'.upper (e x) (e y)) (g : D'.Surface → ℤ),
      FloerAnalysis.IsDomain (range ∘ D'.lower) (range ∘ D'.upper) ψ g →
      ∃ (φ : Cls D.lower D.upper x y) (F : D.Surface → ℤ) (n : ℤ),
        FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ F ∧
          ∀ p ∈ U, g (h p) = F p + n)
    (o õ : TamedOrientations D) (o' : TamedOrientations D') :
    ∃ õ', HaveEqualRatios e h U o õ o' õ' := by
  obtain ⟨μ, hμ⟩ := exists_twist_forward hU e hback o o'
  obtain ⟨χ, hχ, -⟩ := exists_tamedRatioCharacter o õ
  exact ⟨μ õ, fun x y φ ψ F G c hF hG hFG =>
    ⟨χ φ, hχ x y φ, hμ õ x y φ ψ F G c _ hF hG hFG (hχ x y φ)⟩⟩

/-- **Partners on the first diagram**, where its classes have partners on the second. -/
theorem exists_haveEqualRatios_left (hU : IsRegionMap h U)
    (hforth : ∀ (x y : D.Generator) (φ : Cls D.lower D.upper x y) (F : D.Surface → ℤ),
      FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ F →
      ∃ (ψ : Cls D'.lower D'.upper (e x) (e y)) (g : D'.Surface → ℤ) (n : ℤ),
        FloerAnalysis.IsDomain (range ∘ D'.lower) (range ∘ D'.upper) ψ g ∧
          ∀ p ∈ U, g (h p) = F p + n)
    (o : TamedOrientations D) (o' õ' : TamedOrientations D') :
    ∃ õ, HaveEqualRatios e h U o õ o' õ' := by
  obtain ⟨ν, hν⟩ := exists_twist_backward hU e hforth o o'
  obtain ⟨χ, hχ, -⟩ := exists_tamedRatioCharacter o' õ'
  exact ⟨ν õ', fun x y φ ψ F G c hF hG hFG =>
    ⟨χ ψ, hν õ' x y φ ψ F G c _ hF hG hFG (hχ _ _ ψ), hχ _ _ ψ⟩⟩

/-- **Partners have the same signed counts** off the basepoints, where one pair of systems gives
corresponding discs the same signs. -/
theorem HaveEqualRatios.tamedCount_eq {o õ : TamedOrientations D} {o' õ' : TamedOrientations D'}
    (hr : HaveEqualRatios e h U o õ o' õ') {m : Fin D.k} {m' : Fin D'.k} {J : PlusPath D}
    {J' : PlusPath D'} {S : Set D.Generator} {S' : Set D'.Generator} {x y : S} {x' y' : S'}
    (hx : x'.1 = e x.1) (hy : y'.1 = e y.1)
    (horb : ∃ g : levelOrbits D m J x.1 y.1 0 ≃ levelOrbits D' m' J' (e x.1) (e y.1) 0,
      ∀ O (φ : Cls D.lower D.upper x.1 y.1) (ψ : Cls D'.lower D'.upper (e x.1) (e y.1)),
        O.1 ∈ Orbits D.lower D.upper J φ → (g O).1 ∈ Orbits D'.lower D'.upper J' ψ →
        o'.diskSign (x := e x.1) (y := e y.1) J' ψ (g O).1 =
            o.diskSign (x := x.1) (y := y.1) J φ O.1 ∧
          ∀ (F : D.Surface → ℤ) (G : D'.Surface → ℤ),
            FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ F →
            FloerAnalysis.IsDomain (range ∘ D'.lower) (range ∘ D'.upper) ψ G →
              ∀ p ∈ U, G (h p) = F p) :
    tamedCount õ' m' J' S' x' y' 0 = tamedCount õ m J S x y 0 := by
  obtain ⟨x', hx'⟩ := x'
  obtain ⟨y', hy'⟩ := y'
  obtain rfl := hx
  obtain rfl := hy
  obtain ⟨g, hg⟩ := horb
  refine tamedCount_eq_of_levelOrbits õ õ' m m' J J' g fun O φ ψ _ hO hgO => ?_
  obtain ⟨hs, hFG⟩ := hg O φ ψ hO hgO
  obtain ⟨F, hF⟩ := exists_isDomain φ
  obtain ⟨G, hG⟩ := exists_isDomain ψ
  obtain ⟨ε, hε, hε'⟩ := hr _ _ φ ψ F G 0 hF hG fun p hp => by rw [add_zero, hFG F G hF hG p hp]
  exact (FarFloer.Signs.diskSign_eq_mul_of_hasSignRatio hε' J' _).trans
    ((congrArg _ hs).trans (FarFloer.Signs.diskSign_eq_mul_of_hasSignRatio hε J _).symm)

end FurtherProofs.ContactClass

end
