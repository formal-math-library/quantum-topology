/-
Births, saddles, deaths and isotopies as lifts of classes.
-/
import Canon.Lemmas.FoamCategories.Kirby.Moves.BlockMoves
import Canon.Lemmas.FoamCategories.Kirby.Moves.DiscMaps
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.WindowChains
import Canon.Lemmas.FoamCategories.Kirby.Windows.StageTop

/-!
# The steps of movies as lifts

The map of a birth, saddle or death is a lift of the class of a map of one stage, and the map of an
isotopy one of the class of a map of three stages.  The isotopies are exactly the lifts of
isomorphisms.  Over a field a birth, saddle or death between stages without crossings is unique up
to a unit.

## Main results

* `FoamCat.isIsotopyMove_iff`: the isotopies.
* `FoamCat.exists_isMorseMove`: births, saddles and deaths exist.
* `FoamCat.IsMorseMove.eqUpToUnit`: they are unique up to a unit.
-/

open CategoryTheory BarNatan Bicategory
open TemperleyLiebB (Diagram)

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {n m c b pos : ℕ} {S S' : List TowerStage}
  {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
  {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'}

/-- **A local move is the lift** of the class of its map. -/
theorem IsLocalMove.isLift {pre post : List TowerStage} {s s' : TowerStage}
    {B B' : List TowerStage}
    {q : towerAfter (towerAfter n pre) (s' :: B') = towerAfter (towerAfter n pre) (s :: B)}
    {Ψ : (towerComplex k (towerAfter n pre) (s :: B)).1 ⟶
      (castTop q (towerComplex k (towerAfter n pre) (s' :: B'))).1}
    (h : IsLocalMove pre post Ψ f) : IsLift pre.length (blockClass rfl q q Ψ) f :=
  let ⟨hpost, eS, eS', hf⟩ := isLocalMove_iff.1 h
  ⟨pre, post, rfl, hpost, eS, eS', rfl, hf⟩

/-- The class of a map of a block, its number of points above not renamed. -/
theorem blockClass_rfl {B B' : List TowerStage} (q : towerAfter n B' = towerAfter n B)
    (Ψ : (towerComplex k n B).1 ⟶ (castTop q (towerComplex k n B')).1) :
    blockClass rfl q q Ψ = toHtpy.map Ψ :=
  congrArg toHtpy.map (castTopMap_rfl q Ψ)

/-- **The isotopies are the lifts of isomorphisms of three stages** whose diagrams are isotopic. -/
theorem isIsotopyMove_iff : IsIsotopyMove pos f ↔ IsWindowIso pos 3 3 f ∧
    AreIsotopic (towerAfter n (S.take pos)) ((S.drop pos).take 3) ((S'.drop pos).take 3) := by
  constructor
  · rintro ⟨pre, post, x, y, z, x', y', z', q, Ψ, rfl, hw, h⟩
    obtain ⟨-, rfl, rfl, -⟩ := isLocalMove_iff.1 h
    refine ⟨⟨_, _, _, _, rfl, q, _, rfl, rfl, ?_, h.isLift⟩, by simpa using hw⟩
    rw [blockClass_rfl]
    let i : towerArrow k (towerAfter n pre) [x, y, z] rfl ≅
        towerArrow k (towerAfter n pre) [x', y', z'] q :=
      tangleKomIso (HomotopyCategory.isoOfHomotopyEquiv Ψ)
    exact i.isIso_hom
  · rintro ⟨⟨m, c, B, B', hB, hB', g, hl, hl', hg, h⟩, hw⟩
    obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.1 hl
    obtain ⟨x', y', z', rfl⟩ := List.length_eq_three.1 hl'
    obtain ⟨pre, post, rfl, hpost, rfl, rfl, rfl, hf⟩ := h
    subst hB
    let e := asIso g
    let i : toHtpy.obj (towerComplex k (towerAfter n pre) [x, y, z]).1 ≅
        toHtpy.obj (castTop hB' (towerComplex k (towerAfter n pre) [x', y', z'])).1 :=
      ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩
    refine ⟨pre, post, x, y, z, x', y', z', hB', HomotopyCategory.homotopyEquivOfIso i, rfl,
      by simpa using hw, isLocalMove_iff.2 ⟨hpost, rfl, rfl, ?_⟩⟩
    rw [blockClass_rfl]
    exact hf.trans (congrArg (fun g => _ ≫ windowMap pre post rfl hpost g ≫ _)
      (HomotopyCategory.quotient_map_out i.hom).symm)

section Morse

variable [Nontrivial k] {h q q' : ℤ} {w w' : List PlanarPiece} {pre post : List TowerStage}

/-- **A birth, saddle or death is the lift of a class that is not zero**, where its stages have no
crossings. -/
theorem IsMorseMove.exists_isLift {x x' : List PlanarPiece} (hf : IsMorseMove pos x x' f)
    (hl : pre.length = pos)
    (hm : towerAfter n pre = m) (eS : S = pre ++ ([(h, q, w)] ++ post)) {post' : List TowerStage}
    (eS' : S' = pre ++ ([(h, q', w')] ++ post')) (hp : IsPlanarWord m c w)
    (hp' : IsPlanarWord m c w') :
    ∃ g : towerArrow k m [(h, q, w)] hp.after ⟶ towerArrow k m [(h, q', w')] hp'.after,
      g ≠ 0 ∧ IsLift pos g f := by
  obtain ⟨pre₁, post₁, x, x', e, Ψ, hl₁, -, -, hΨ, H⟩ := hf
  have H' := H.isLift
  obtain ⟨hpost, eT, eT', -⟩ := isLocalMove_iff.1 H
  obtain ⟨rfl, rfl, -⟩ := cut_stage (eS.symm.trans eT) (hl.trans hl₁.symm)
  obtain ⟨-, rfl, -⟩ := cut_stage (eS'.symm.trans eT') rfl
  subst hm
  obtain rfl : towerAfter (towerAfter n pre) [(h, q, w)] = c := hp.after
  refine ⟨_, ?_, hl₁ ▸ H'⟩
  rw [blockClass_rfl]
  exact hΨ.map_ne_zero (summandData_stage hp.fits (hasSmoothing_planarSmoothing hp) h q rfl)
    (summandData_stage hp'.fits (hasSmoothing_planarSmoothing hp') h q' e)

/-- **Discs between two planar stages** of the right degree give a birth, saddle or death. -/
theorem exists_isMorseMove {D D' : Diagram m c} {l l' : ℕ} (hp : IsPlanarWord m c w)
    (hp' : IsPlanarWord m c w') (hs : HasSmoothing k m w D l) (hs' : HasSmoothing k m w' D' l')
    (ha : IsApart (q - q') D l D' l') (hm : towerAfter n pre = m) (hpost : towerAfter c post = b)
    (eS : S = pre ++ ([(h, q, w)] ++ post)) (eS' : S' = pre ++ ([(h, q', w')] ++ post)) :
    ∃ f : towerArrow k n S hS ⟶ towerArrow k n S' hS', IsMorseMove pre.length w w' f := by
  subst hm
  obtain rfl : towerAfter (towerAfter n pre) [(h, q, w)] = c := hp.after
  obtain ⟨Ψ, hΨ⟩ := exists_isDiscMap (summandData_stage hp.fits hs h q rfl)
    (summandData_stage hp'.fits hs' h q' hp'.after) ha
  exact ⟨_, pre, post, (h, q, w), (h, q', w'), hp'.after, Ψ, rfl, rfl, rfl, hΨ,
    isLocalMove_iff.2 ⟨hpost, eS, eS', rfl⟩⟩

/-- **A birth, saddle or death is the move of its stage** up to a unit, over a field. -/
theorem IsMorseMove.eqUpToUnit {K : Type} [Field K] {x x' : List PlanarPiece}
    {f F : towerArrow K n S hS ⟶ towerArrow K n S' hS'} (hf : IsMorseMove pos x x' f)
    (hF : IsTopMove pos F) : EqUpToUnit K f F := by
  obtain ⟨m, c, h, q, q', w, w', hp, hp', ht, l⟩ := hF
  obtain ⟨pre, post, hm, -, eS, eS', hl, -⟩ := id l
  obtain ⟨g, hg, l'⟩ := hf.exists_isLift hl hm eS eS' hp hp'
  exact l'.eqUpToUnit l (eqUpToUnit_topClass h ht hg)

end Morse

end FoamCat

end
