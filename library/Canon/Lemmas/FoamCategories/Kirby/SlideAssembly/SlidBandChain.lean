/-
The ring of a band sum read at the states of an annulus of the slid component.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.ForeignWay
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidRings

/-!
# The ring of a band sum at the states of an annulus

An annulus of the slid component stands first in the states with the cup at the mark of that
component and then in those beside its waiting cup.  Read there, a birth, the way of the slid
component, a move across the band, the way of the other component and a closing move are a shift
of the middle stage, a birth in the window of the first segment, a chain, a map at the cut, a
chain and a map at the cut, each with free classes.

## Main results

* `FoamCat.TangleMarking.IsForeignSite.exists_bandSumChain`: **the ring at these states**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat.TangleMarking.IsForeignSite

open PlanarPiece (move)

variable {k : Type} [Field k] {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}
  {M : TangleMarking T} {m₁ : Fin r → ℕ} {i c : Fin r} {a b P₀ : ℕ}
  (H : M.IsForeignSite m₁ i c a b P₀) {q q' : ℕ → ℤ}

include H

/-- The mark of `c` is the place beside that of `i`. -/
theorem point_eq : M.point c = ((M.point i).1, M.besidePlace i P₀) := by
  obtain ⟨y, -, -, -, hne⟩ := H.markPoint
  refine Prod.ext H.level ?_
  rcases H.turn.mark with e | e <;> rcases H.site.mark with e' | e' <;>
    simp [besidePlace, e, e'] at hne ⊢

/-- **The moves across the band are free**, either way, if neither state closes a circle. -/
theorem isFreeLift_across {μ β : List PlanarPiece}
    {hμ : IsPlanarWord H.turn.siteWidth H.turn.siteWidth' μ}
    {hβ : IsPlanarWord H.site.siteWidth H.site.siteWidth' β}
    (lμ : HasLoops k (M.siteStrands (addTwo m₁ c) c)
      ((M.endWord m₁ c b P₀ μ).map (move (M.siteOffset (addTwo m₁ c) c P₀))) 0)
    (lβ : HasLoops k (M.siteStrands (addTwo m₁ c) i)
      ((M.startWord (addTwo m₁ c) i a P₀ β).map (move (M.siteOffset (addTwo m₁ c) i P₀))) 0)
    {g : ℤ} :
    (∀ {θ : H.turn.passArrow k H.turn.passEnd q q' g hμ ⟶
        H.site.passArrow k H.site.passStart q q' g hβ},
      IsStageMove (2 * (M.point c).1) _ _ (H.turn.towerAfter_passTower H.turn.passEnd hμ q q' g)
        (H.site.towerAfter_passTower H.site.passStart hβ q q' g) θ →
      IsFreeLift (2 * (M.point i).1) 3 θ) ∧
    ∀ {θ : H.site.passArrow k H.site.passStart q q' g hβ ⟶
        H.turn.passArrow k H.turn.passEnd q q' g hμ},
      IsStageMove (2 * (M.point c).1) _ _ (H.site.towerAfter_passTower H.site.passStart hβ q q' g)
        (H.turn.towerAfter_passTower H.turn.passEnd hμ q q' g) θ →
      IsFreeLift (2 * (M.point i).1) 3 θ := by
  have pn : ∀ (m : Fin r → ℕ) (l : Fin r), M.IsSiteWord m l P₀ [] := fun m l => ⟨trivial, rfl, rfl⟩
  obtain ⟨eT, -, en⟩ := IsBandSite.siteTower_beside (q := q) (q' := q')
    H.point_eq (addTwo m₁ c) g []
  obtain ⟨pre, post, B, B', hl, hlB, hlB', hpre, -, e, e', p, p', eh, eq, eS, eS'⟩ :=
    H.turn.exists_cutPair H.turn.passEnd _ (M.reachedMultiplicity_end m₁ c)
      (M.endWord m₁ c b P₀) q q' (H.turn.endWin q q') (g := g) (g₁ := g) (pn (addTwo m₁ c) c) hμ
  obtain ⟨pre₁, post₁, C, C', hl₁, hlC, hlC', hpre₁, -, v₁, v₁', p₁, p₁', eh₁, eq₁, eS₁, eS₁'⟩ :=
    H.site.exists_cutPair H.site.passStart _ (M.reachedMultiplicity_start _ i)
      (M.startWord _ i a P₀) q q' (H.site.startWin q q') (g := g) (g₁ := g) (pn (addTwo m₁ c) i) hβ
  obtain ⟨rfl, e₂⟩ := List.append_inj (eS.symm.trans (eT.trans eS₁))
    (hl.trans ((congrArg (2 * ·) H.level).trans hl₁.symm))
  obtain ⟨rfl, rfl⟩ := List.append_inj e₂ (hlB.trans hlC.symm)
  refine ⟨fun hθ => ?_, fun hθ => ?_⟩ <;> rw [H.level] at hθ
  · exact isFreeLift_planar hl₁ hlB' hlC' hpre ((wordAfter_stagesWord _ _).symm.trans p'.after)
      ((wordAfter_stagesWord _ _).symm.trans (en.symm ▸ p₁').after) eS' eS₁' p'.crossings
      p₁'.crossings (e'.symm ▸ lμ) (en.symm ▸ v₁'.symm ▸ lβ) (eh.symm.trans eh₁) (δ := 0)
      (by omega) (by norm_num) hθ
  · exact isFreeLift_planar hl₁ hlC' hlB' hpre
      ((wordAfter_stagesWord _ _).symm.trans (en.symm ▸ p₁').after)
      ((wordAfter_stagesWord _ _).symm.trans p'.after) eS₁' eS' p₁'.crossings p'.crossings
      (en.symm ▸ v₁'.symm ▸ lβ) (e'.symm ▸ lμ) (eh₁.symm.trans eh) (δ := 0) (by omega)
      (by norm_num) hθ

variable {β γ Bp : List PlanarPiece}
  {hβ : IsPlanarWord (M.siteOffset m₁ c (P₀ + 2) - M.siteOffset m₁ c P₀)
    (M.siteOffset m₁ c (P₀ + 2) - M.siteOffset m₁ c P₀) β}
  {hγ : IsPlanarWord H.site.siteWidth H.site.siteWidth' (M.ringWord m₁ c b P₀ γ)}
  {hW₀ : M.IsSiteWord m₁ c P₀ β}
  {hBp : M.IsSiteWord (Function.update (addTwo m₁ c) i (addTwo m₁ c i + 2)) i P₀ Bp}

/-- **The ring of a band sum at the states of an annulus**: a shift, a birth in the first window, a
chain, a map at the cut, a chain and a map at the cut. -/
theorem exists_bandSumChain {hst : IsPassState (M.path c).length 1 false}
    (hcβ : IsCapsCups H.turn.siteWidth (M.ringWord m₁ c b P₀ β))
    (hcγ : IsCapsCups H.site.siteWidth (M.ringWord m₁ c b P₀ γ))
    (lβ : HasLoops k (M.siteStrands m₁ c) (β.map (move (M.siteOffset m₁ c P₀))) 0)
    (lβ' : HasLoops k (M.siteStrands m₁ c) ((M.startWord m₁ c b P₀ (M.ringWord m₁ c b P₀ β)).map
      (move (M.siteOffset m₁ c P₀))) 1)
    (lμ : HasLoops k (M.siteStrands (addTwo m₁ c) c)
      ((M.endWord m₁ c b P₀ (M.ringWord m₁ c b P₀ β)).map
        (move (M.siteOffset (addTwo m₁ c) c P₀))) 0)
    (lγ : HasLoops k (M.siteStrands (addTwo m₁ c) i)
      ((M.startWord (addTwo m₁ c) i a P₀ (M.ringWord m₁ c b P₀ γ)).map
        (move (M.siteOffset (addTwo m₁ c) i P₀))) 0)
    (lγ' : HasLoops k (M.siteStrands (Function.update (addTwo m₁ c) i (addTwo m₁ c i + 2)) i)
      ((M.endWord (addTwo m₁ c) i a P₀ (M.ringWord m₁ c b P₀ γ)).map (move
        (M.siteOffset (Function.update (addTwo m₁ c) i (addTwo m₁ c i + 2)) i P₀))) 0)
    (lB : HasLoops k (M.siteStrands (Function.update (addTwo m₁ c) i (addTwo m₁ c i + 2)) i)
      (Bp.map (move
        (M.siteOffset (Function.update (addTwo m₁ c) i (addTwo m₁ c i + 2)) i P₀))) 0)
    {g : ℤ}
    {B : H.turn.siteArrow k q q' g hW₀ ⟶
      H.turn.passArrow k H.turn.passStart q q' (g - 1) (H.turn.planar_ringWord hβ)}
    {θ : H.turn.passArrow k H.turn.passEnd q q' (g - 1) (H.turn.planar_ringWord hβ) ⟶
      H.site.passArrow k H.site.passStart q q' (g - 1) hγ}
    {E : H.site.passArrow k H.site.passEnd q q' (g - 1) hγ ⟶
      H.site.update.siteArrow k q q' g hBp}
    (hB : IsStageMove (2 * (M.point c).1) _ _ (H.turn.towerAfter_siteTower q q' g hW₀)
      (H.turn.towerAfter_passTower H.turn.passStart (H.turn.planar_ringWord hβ) q q' (g - 1)) B)
    (hθ : IsStageMove (2 * (M.point c).1) _ _
      (H.turn.towerAfter_passTower H.turn.passEnd (H.turn.planar_ringWord hβ) q q' (g - 1))
      (H.site.towerAfter_passTower H.site.passStart hγ q q' (g - 1)) θ)
    (hE : IsStageMove (2 * (M.point i).1) _ _
      (H.site.towerAfter_passTower H.site.passEnd hγ q q' (g - 1))
      (H.site.update.towerAfter_siteTower q q' g hBp) E) :
    let up := M.runsUp (M.point c)
    let j := (M.point c).1
    ∃ (σ : H.turn.siteArrow k q q' g hW₀ ⟶
        H.turn.siteArrow k (startShift (!up) j 1 q) (startShift up j 1 q') (g - 1) hW₀)
      (b' : H.turn.siteArrow k (startShift (!up) j 1 q) (startShift up j 1 q') (g - 1) hW₀ ⟶
        H.turn.straddledArrow k hst q q' (g - 1) hβ)
      (χ : H.turn.straddledArrow k hst q q' (g - 1) hβ ⟶
        H.turn.straddledArrow k H.turn.passEnd q q' (g - 1) hβ)
      (t : H.turn.straddledArrow k H.turn.passEnd q q' (g - 1) hβ ⟶
        H.foreignArrow k H.site.passStart q q' (g - 1) hγ)
      (χ' : H.foreignArrow k H.site.passStart q q' (g - 1) hγ ⟶
        H.foreignArrow k H.site.passEnd q q' (g - 1) hγ)
      (e : H.foreignArrow k H.site.passEnd q q' (g - 1) hγ ⟶
        H.site.update.siteArrow k q q' g hBp),
      IsWindowIso (2 * j) 3 3 σ ∧
      IsFreeLift (if M.stepLevel c 0 < j then 2 * M.stepLevel c 0
        else 2 * M.stepLevel c 0 + 2) 3 b' ∧
      H.turn.IsStraddledChain k hβ (M.path c).length χ ∧ IsFreeLift (2 * (M.point i).1) 3 t ∧
      H.IsForeignChain k hγ (M.path i).length χ' ∧ IsFreeLift (2 * (M.point i).1) 3 e ∧
      EqUpToUnit k (B ≫ H.turn.wayFamily k q q' (g - 1) _ (H.turn.planar_ringWord hβ) ≫ θ ≫
          H.site.wayFamily k q q' (g - 1) _ hγ ≫ E)
        (σ ≫ b' ≫ χ ≫ t ≫ χ' ≫ e) := by
  intro up j
  obtain ⟨σ, b', χ, κ, hσ, hb, hχ, hκ, eJ⟩ := H.turn.exists_straddledHead
    (hst := hst) (hsL := H.turn.passEnd) hcβ lβ lβ' hB
  obtain ⟨κ₀, χ', κ', _, hκ₀, hχ', hκ', eI⟩ :=
    H.exists_wayFamily_eq (k := k) (q := q) (q' := q') (g := g - 1) (hγ := hγ) hcγ
  obtain ⟨pre, post, C, C', hl, hlC, hlC', hpre, -, v₁, v₁', p₁, p₁', eh₁, eq₁, eT, eT'⟩ :=
    H.site.exists_cutPair H.site.passEnd _ (M.reachedMultiplicity_end _ i)
      (M.endWord _ i a P₀) q q' (H.site.endWin q q') (g := g) (g₁ := g - 1) hBp hγ
  have hEf : IsFreeLift (2 * (M.point i).1) 3 E :=
    isFreeLift_planar hl hlC' hlC hpre ((wordAfter_stagesWord _ _).symm.trans p₁'.after)
      ((wordAfter_stagesWord _ _).symm.trans p₁.after) eT' eT p₁'.crossings p₁.crossings
      (v₁'.symm ▸ lγ') (v₁.symm ▸ lB) eh₁.symm (δ := -1) (by omega) (by norm_num) hE
  refine ⟨σ, b', χ, κ ≫ θ ≫ inv κ₀, χ', κ' ≫ E, hσ, hb, hχ, ?_, hχ',
    hEf.iso_comp hκ'.isWindowIso, ?_⟩
  · exact (((H.isFreeLift_across lμ lγ).1 hθ).comp_iso hκ₀.isWindowIso.inv).iso_comp (H.level ▸ hκ)
  · simpa only [eI, Category.assoc] using
      eJ.comp_right (θ ≫ H.site.wayFamily k q q' (g - 1) _ hγ ≫ E)

end FoamCat.TangleMarking.IsForeignSite

end
