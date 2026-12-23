/-
The ends of the levels of a band as lines of satellite functors.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.LevelRings
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.OtherLevels
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandLadder
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.LineStages
import Canon.Lemmas.FoamCategories.Kirby.Invariance.MarkShift

/-!
# The ends of the levels of a band

A satellite functor at a marking takes a tuple of colours to the cable of the marking and a
generator to the map of the generator there.  So a family of complexes with isomorphisms from the
cables of one component, under which its maps are those of the generators up to units, is the line
of the functor at that component.  The level of a band site without a band is such a family: the
cables are cut at the level of the mark, a dot becomes the dot at a bottom end and an annulus the
ring at the same place, the places being counted from the band.

## Main definitions

* `FoamCat.TangleMarking.IsSatelliteAt`: a functor with the values of a satellite at a marking.

## Main results

* `FoamCat.TangleMarking.IsSatelliteAt.exists_lineSquare`: an end of levels on the line.
* `FoamCat.TangleMarking.IsSatelliteAt.exists_levelLine`: a level matching cables on the line.
* `FoamCat.TangleMarking.IsBandSite.eqUpToUnit_levelZeroGen`: the generators at the level without
  a band are those of the cables.
* `FoamCat.TangleMarking.IsBandSite.exists_levelZeroFamily`: the cables as that level, at all
  shifts by one family.
* `FoamCat.TangleMarking.IsSatelliteAt.exists_levelZeroSquare`: a square of that level on the line.
-/

open CategoryTheory BarNatan CategoryTheory.Limits

attribute [local instance] FoamCat.Indization.preadditive FoamCat.Indization.linear

noncomputable section

namespace FoamCat

namespace TangleMarking

variable {k : Type} [Field k] {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}

/-- The values of `Φ` are the cables of the marking and maps of its generators. -/
def IsSatelliteAt (M : TangleMarking T)
    (Φ : (Fin r → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length))
    (e : ∀ t m, Φ.obj (powerTuple k t m) ≅ M.cableObj k t m) : Prop :=
  ∀ (g : DottedTLGen) (t : Fin r → ℤ) (m : Fin r → ℕ) (i : Fin r) (a b : ℕ)
    (hn : a + g.dom + b = m i), ∃ f, M.IsGenMap g i a t (Function.update t i (t i - g.degree)) m
        (Function.update m i (a + g.cod + b)) f ∧
      Φ.map (tupleGen g t m i a b hn) = (e t m).hom ≫ f ≫ (e _ _).inv

variable {n : ℕ} {T : FramedTangle (n + 1) u v}

/-- **The line of a satellite functor at a component**: the cables, and each generator a map of
the generator at the component. -/
theorem IsSatelliteAt.exists_lineMap {M : TangleMarking T}
    {Φ : (Fin (n + 1) → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length)}
    {e : ∀ t m, Φ.obj (powerTuple k t m) ≅ M.cableObj k t m} (he : M.IsSatelliteAt Φ e)
    (i : Fin (n + 1)) (t : Fin n → ℤ) (μ : Fin n → ℕ) (g : DottedTLGen) (a b : ℕ) {s s' : ℤ}
    {N N' : ℕ} (hn : a + g.dom + b = N) (hm : a + g.cod + b = N') (hd : g.degree = s - s')
    (f : M.cableObj k (i.insertNth s t) (i.insertNth N μ) ⟶
      M.cableObj k (i.insertNth s' t) (i.insertNth N' μ))
    (hf : M.IsGenMap g i a (i.insertNth s t) (i.insertNth s' t) (i.insertNth N μ)
      (i.insertNth N' μ) f) :
    ∃ c : kˣ, (g = .dot → c = 1) ∧
      ((insertPowers i Φ).map (ShiftedDottedTL.gen g a b hn hm hd)).app
          ((otherPlaces _ i).obj (powerTuple k t μ)) ≫ (M.lineCable e i t μ s' N').hom =
        (c : k) • ((M.lineCable e i t μ s N).hom ≫ f) := by
  have ho : ∀ l, l ≠ i →
      i.insertNth (α := fun _ => ℤ) s t l = i.insertNth (α := fun _ => ℤ) s' t l ∧
      i.insertNth (α := fun _ => ℕ) N μ l = i.insertNth (α := fun _ => ℕ) N' μ l :=
    fun l hl => by
      obtain ⟨p, rfl⟩ := Fin.exists_succAbove_eq hl
      simp
  obtain ⟨h₁, h₂, eq⟩ := ShiftedDottedTL.line_map_gen (t := i.insertNth s t)
    (t' := i.insertNth s' t) (m := i.insertNth N μ) (m' := i.insertNth N' μ) i g a b hn hm hd
    ((otherPlaces _ i).obj (powerTuple k t μ)) (by simp) (by simp) (by simp) (by simp) ho
    fun l => (colourInsert_obj_other i _ l.2).symm.trans
      (congrFun (colourInsert_powerTuple (k := k) i t μ s N) l.1)
  change ∃ c : kˣ, _ ∧ Φ.map ((Prod.sectR ((otherPlaces _ i).obj (powerTuple k t μ))
    (ShiftedDottedTL k) ⋙ colourInsert i).map (ShiftedDottedTL.gen g a b hn hm hd)) ≫ _ = _
  rw [eq]
  have hn' : a + g.dom + b = i.insertNth (α := fun _ => ℕ) N μ i := by simpa using hn
  have hm' : a + g.cod + b = i.insertNth (α := fun _ => ℕ) N' μ i := by simpa using hm
  have hd' : g.degree = i.insertNth (α := fun _ => ℤ) s t i -
      i.insertNth (α := fun _ => ℤ) s' t i := by simpa using hd
  obtain ⟨f₀, hf₀, e₀⟩ : ∃ f₀, M.IsGenMap g i a (i.insertNth s t) (i.insertNth s' t)
      (i.insertNth N μ) (i.insertNth N' μ) f₀ ∧
      Φ.map (ShiftedDottedTL.genAt i g a b hn' hm' hd' ho) =
        (e _ _).hom ≫ f₀ ≫ (e (i.insertNth s' t) (i.insertNth N' μ)).inv := by
    have gen : ∀ (t' : Fin (n + 1) → ℤ) (m' : Fin (n + 1) → ℕ)
        (_ : t' = Function.update (i.insertNth s t) i
          (i.insertNth (α := fun _ => ℤ) s t i - g.degree))
        (_ : m' = Function.update (i.insertNth N μ) i (a + g.cod + b))
        (hm' : a + g.cod + b = m' i)
        (hd' : g.degree = i.insertNth (α := fun _ => ℤ) s t i - t' i)
        (ho : ∀ l, l ≠ i → i.insertNth (α := fun _ => ℤ) s t l = t' l ∧
          i.insertNth (α := fun _ => ℕ) N μ l = m' l),
        ∃ f₀, M.IsGenMap g i a (i.insertNth s t) t' (i.insertNth N μ) m' f₀ ∧
          Φ.map (ShiftedDottedTL.genAt i g a b hn' hm' hd' ho) =
            (e _ _).hom ≫ f₀ ≫ (e t' m').inv := by
      rintro _ _ rfl rfl _ _ _
      obtain ⟨f₀, hf₀, e₀⟩ := he g _ _ i a b hn'
      exact ⟨f₀, hf₀, by rw [ShiftedDottedTL.genAt_eq_tupleGen]; exact e₀⟩
    refine gen _ _ (funext fun l => ?_) (funext fun l => ?_) hm' hd' ho
    · rcases eq_or_ne l i with rfl | hl
      · simp; omega
      · rw [Function.update_of_ne hl]
        exact (ho l hl).1.symm
    · rcases eq_or_ne l i with rfl | hl
      · simp; omega
      · rw [Function.update_of_ne hl]
        exact (ho l hl).2.symm
  obtain ⟨c, hc, rfl⟩ := M.exists_unit_of_isGenMap g hn' hm' hd' ho hf₀ hf
  refine ⟨c, hc, ?_⟩
  rw [Functor.map_comp, Functor.map_comp, e₀, eqToHom_map, eqToHom_map]
  show (eqToHom _ ≫ ((e _ _).hom ≫ ((c : k) • f) ≫ (e _ _).inv) ≫ eqToHom _) ≫
      eqToHom (insertPowers_obj_obj i Φ t μ s' N') ≫ (e _ _).hom =
    (c : k) • ((eqToHom (insertPowers_obj_obj i Φ t μ s N) ≫ (e _ _).hom) ≫ f)
  simp only [Category.assoc, Linear.comp_smul, Linear.smul_comp]
  congr 3
  erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Iso.inv_hom_id, Category.comp_id]

/-- **An end of levels on the line**: where maps between objects identified with the cables match
a generator at the component up to a unit, the identifications carry them to that generator of
the line up to a unit. -/
theorem IsSatelliteAt.exists_lineSquare {M : TangleMarking T}
    {Φ : (Fin (n + 1) → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length)}
    {e : ∀ t m, Φ.obj (powerTuple k t m) ≅ M.cableObj k t m} (he : M.IsSatelliteAt Φ e)
    (i : Fin (n + 1)) (t : Fin n → ℤ) (μ : Fin n → ℕ) (g : DottedTLGen) {a b : ℕ} {s s' : ℤ}
    {N N' : ℕ} (hn : a + g.dom + b = N) (hm : a + g.cod + b = N') (hd : g.degree = s - s')
    {X X' : TangleHomotopyCategory k (u.length + v.length)}
    (θ : M.cableObj k (i.insertNth s t) (i.insertNth N μ) ≅ X)
    (θ' : M.cableObj k (i.insertNth s' t) (i.insertNth N' μ) ≅ X') (G : X ⟶ X')
    (hG : ∀ f, M.IsGenMap g i a (i.insertNth s t) (i.insertNth s' t) (i.insertNth N μ)
      (i.insertNth N' μ) f → ∃ c : kˣ, f ≫ θ'.hom = (c : k) • (θ.hom ≫ G)) :
    ∃ c : kˣ, Ind.yoneda.map G ≫
        (Ind.yoneda.mapIso (θ'.symm ≪≫ (M.lineCable e i t μ s' N').symm)).hom =
      (c : k) • ((Ind.yoneda.mapIso (θ.symm ≪≫ (M.lineCable e i t μ s N).symm)).hom ≫
        (indLine i Φ t μ).map (ShiftedDottedTL.gen g a b hn hm hd)) := by
  obtain ⟨f, hf⟩ := M.exists_isGenMap (k := k) g (i := i) (a := a) (b := b)
    (t := i.insertNth s t) (t' := i.insertNth s' t) (m := i.insertNth N μ)
    (m' := i.insertNth N' μ) (by simpa using hn) (by simpa using hm) (by simpa using hd)
    fun l hl => by obtain ⟨p, rfl⟩ := Fin.exists_succAbove_eq hl; simp
  obtain ⟨c, hc⟩ := hG f hf
  obtain ⟨c', -, hc'⟩ := he.exists_lineMap i t μ g a b hn hm hd f hf
  have hyl := Indization.yoneda_linear (k := k)
    (A := TangleHomotopyCategory k (u.length + v.length))
  refine ⟨c⁻¹ * c'⁻¹, ?_⟩
  have key : G ≫ θ'.inv ≫ (M.lineCable e i t μ s' N').inv =
      ((c⁻¹ * c'⁻¹ : kˣ) : k) • (θ.inv ≫ (M.lineCable e i t μ s N).inv ≫
        ((insertPowers i Φ).map (ShiftedDottedTL.gen g a b hn hm hd)).app
          ((otherPlaces _ i).obj (powerTuple k t μ))) := by
    rw [← cancel_epi θ.hom, Linear.comp_smul, Iso.hom_inv_id_assoc,
      ← cancel_mono (M.lineCable e i t μ s' N').hom, Linear.smul_comp, Category.assoc,
      Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, hc',
      Linear.comp_smul, Iso.inv_hom_id_assoc, smul_smul, ← cancel_mono θ'.hom]
    simp [hc, smul_smul]
  simp only [Functor.mapIso_hom, Iso.symm_hom, Iso.trans_hom]
  rw [← Functor.map_comp, key, Functor.map_smul]
  congr 1
  simp only [Functor.map_comp, Category.assoc]
  rfl

namespace IsBandSite

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {M : TangleMarking T}
  {m : Fin r → ℕ} {i : Fin r} {a P₀ w : ℕ} (h : M.IsBandSite m i a P₀)
  {q q' : ℕ → ℤ}

include h

/-- An annulus born is a ring, the target given by other names. -/
theorem eqUpToUnit_annulusBirth_of_eq {t : Fin r → ℤ} {g : ℤ} (hs : M.IsCutShift i t q q' g)
    {m' : Fin r → ℕ} (em : m' = Function.update m i (m i + 2)) {a'' : ℕ}
    (h' : M.IsBandSite m' i a'' P₀) {β β' W : List PlanarPiece} (eβ : β = [])
    (eβ' : β' = M.ringWord m i a P₀ []) (eW : W = []) {hβ : M.IsSiteWord m i P₀ β}
    {hβ' : IsPlanarWord h.siteWidth h.siteWidth' β'}
    {hW : M.IsSiteWord (Function.update m i (m i + 2)) i P₀ W} {hW' : M.IsSiteWord m' i P₀ W}
    {θ : M.colourArrow k t m ⟶ h.siteArrow k q q' g hβ}
    {θ' : M.colourArrow k t m' ⟶ h'.siteArrow k q q' g hW'}
    (hθ : IsWindowIso (2 * (M.point i).1) 1 3 θ) (hθ' : IsWindowIso (2 * (M.point i).1) 1 3 θ')
    {f : M.colourArrow k t m ⟶ M.colourArrow k t m'}
    (hf : IsBirthMovie M t t m m' i a (M.towerAfter_colourTower t m)
      (M.towerAfter_colourTower t m') f)
    {R : h.siteArrow k q q' g hβ ⟶ h.update.siteArrow k q q' g hW}
    (hR : h.IsRingBirth hβ hβ' hW R)
    (e : h.update.siteArrow k q q' g hW = h'.siteArrow k q q' g hW') :
    EqUpToUnit k (f ≫ θ') (θ ≫ R ≫ eqToHom e) := by
  subst em eβ eβ' eW
  rw [eqToHom_refl, Category.comp_id]
  exact h.eqUpToUnit_annulusBirth hs hθ hθ' hf hR

/-- An annulus dying is a ring, the source given by other names. -/
theorem eqUpToUnit_annulusDeath_of_eq {t : Fin r → ℤ} {g : ℤ} (hs : M.IsCutShift i t q q' g)
    {m' : Fin r → ℕ} (em : m' = Function.update m i (m i + 2)) {a'' : ℕ}
    (h' : M.IsBandSite m' i a'' P₀) {β β' W : List PlanarPiece} (eβ : β = [])
    (eβ' : β' = M.ringWord m i a P₀ []) (eW : W = []) {hβ : M.IsSiteWord m i P₀ β}
    {hβ' : IsPlanarWord h.siteWidth h.siteWidth' β'}
    {hW : M.IsSiteWord (Function.update m i (m i + 2)) i P₀ W} {hW' : M.IsSiteWord m' i P₀ W}
    {θ : M.colourArrow k t m ⟶ h.siteArrow k q q' g hβ}
    {θ' : M.colourArrow k t m' ⟶ h'.siteArrow k q q' g hW'}
    (hθ : IsWindowIso (2 * (M.point i).1) 1 3 θ) (hθ' : IsWindowIso (2 * (M.point i).1) 1 3 θ')
    {f : M.colourArrow k t m' ⟶ M.colourArrow k t m}
    (hf : IsDeathMovie M t t m' m i a (M.towerAfter_colourTower t m')
      (M.towerAfter_colourTower t m) f)
    {R : h.update.siteArrow k q q' g hW ⟶ h.siteArrow k q q' g hβ}
    (hR : h.IsRingDeath hβ hβ' hW R)
    (e : h'.siteArrow k q q' g hW' = h.update.siteArrow k q q' g hW) :
    EqUpToUnit k (f ≫ θ) (θ' ≫ eqToHom e ≫ R) := by
  subst em eβ eβ' eW
  rw [eqToHom_refl, Category.id_comp]
  exact h.eqUpToUnit_annulusDeath hs hθ hθ' hf hR

variable (hw : (M.siteLevel m i)[M.besidePlace i P₀]? = some w)

/-- **A cup at the level without a band is an annulus born.** -/
theorem eqUpToUnit_levelCup_annulus {t : Fin r → ℤ} {g₀ s : ℤ}
    (hs : M.IsCutShift i t q q' (g₀ - s)) {N N' a' : ℕ}
    {θ : M.colourArrow k t (Function.update m i N) ⟶ h.bandLevel hw k q q' g₀ 0 s N}
    {θ' : M.colourArrow k t (Function.update m i N') ⟶ h.bandLevel hw k q q' g₀ 0 s N'}
    (hθ : IsWindowIso (2 * (M.point i).1) 1 3 θ) (hθ' : IsWindowIso (2 * (M.point i).1) 1 3 θ')
    {f : M.colourArrow k t (Function.update m i N) ⟶ M.colourArrow k t (Function.update m i N')}
    (hf : IsBirthMovie M t t (Function.update m i N) (Function.update m i N') i a'
      (M.towerAfter_colourTower _ _) (M.towerAfter_colourTower _ _) f)
    {R : h.bandLevel hw k q q' g₀ 0 s N ⟶ h.bandLevel hw k q q' g₀ 0 s N'}
    (hR : h.IsLevelCup hw k q q' g₀ 0 a' R) :
    EqUpToUnit k (f ≫ θ') (θ ≫ R) := by
  obtain ⟨ha, rfl, hβ', hW, e, R₀, hR₀, rfl⟩ := hR
  exact (h.colourAt (N + 0) a' ha).eqUpToUnit_annulusBirth_of_eq
    (hW' := h.isSiteWord_levelBand hw (N + 2) 0) hs (by simp) (h.colour (N + 2))
    (M.levelBand_zero N) (by rw [M.levelBand_zero]) (M.levelBand_zero _) hθ hθ' hf hR₀ e

/-- **A cap at the level without a band is an annulus dying.** -/
theorem eqUpToUnit_levelCap_annulus {t : Fin r → ℤ} {g₀ s : ℤ}
    (hs : M.IsCutShift i t q q' (g₀ - s)) {N N' a' : ℕ}
    {θ : M.colourArrow k t (Function.update m i N) ⟶ h.bandLevel hw k q q' g₀ 0 s N}
    {θ' : M.colourArrow k t (Function.update m i N') ⟶ h.bandLevel hw k q q' g₀ 0 s N'}
    (hθ : IsWindowIso (2 * (M.point i).1) 1 3 θ) (hθ' : IsWindowIso (2 * (M.point i).1) 1 3 θ')
    {f : M.colourArrow k t (Function.update m i N') ⟶ M.colourArrow k t (Function.update m i N)}
    (hf : IsDeathMovie M t t (Function.update m i N') (Function.update m i N) i a'
      (M.towerAfter_colourTower _ _) (M.towerAfter_colourTower _ _) f)
    {R : h.bandLevel hw k q q' g₀ 0 s N' ⟶ h.bandLevel hw k q q' g₀ 0 s N}
    (hR : h.IsLevelCap hw k q q' g₀ 0 a' R) :
    EqUpToUnit k (f ≫ θ) (θ' ≫ R) := by
  obtain ⟨ha, rfl, hβ', hW, e, R₀, hR₀, rfl⟩ := hR
  exact (h.colourAt (N + 0) a' ha).eqUpToUnit_annulusDeath_of_eq
    (hW' := h.isSiteWord_levelBand hw (N + 2) 0) hs (by simp) (h.colour (N + 2))
    (M.levelBand_zero N) (by rw [M.levelBand_zero]) (M.levelBand_zero _) hθ hθ' hf hR₀ e

variable (k) in
/-- **The cables are the levels without a band**, by one family at all shifts, exactly on dots:
those of the middle stage, and those at other stages or at the lower stage of the site. -/
theorem exists_levelZeroFamily (N : ℕ) :
    ∃ θ : ∀ (t : Fin r → ℤ) (q q' : ℕ → ℤ) (g : ℤ), M.IsCutShift i t q q' g →
        (M.colourArrow k t (Function.update m i N) ⟶ h.bandArrow hw k q q' N 0 g),
      (∀ t q q' g (hs : M.IsCutShift i t q q' g), IsIso (θ t q q' g hs) ∧
        IsWindowIso (2 * (M.point i).1) 1 3 (θ t q q' g hs)) ∧
      (∀ {t t' : Fin r → ℤ} {q q' : ℕ → ℤ} {g g' : ℤ} (hs : M.IsCutShift i t q q' g)
        (hs' : M.IsCutShift i t' q q' g') (_ : g + 2 = g') {x : ℕ}
        (_ : M.siteOffset (Function.update m i N) i P₀ + x <
          M.siteStrands (Function.update m i N) i)
        {f : M.colourArrow k t (Function.update m i N) ⟶
          M.colourArrow k t' (Function.update m i N)},
        IsPointDot (2 * (M.point i).1)
          (Sum.inl (M.siteOffset (Function.update m i N) i P₀ + x)) f →
          f ≫ θ t' q q' g' hs' = θ t q q' g hs ≫ h.bandDotAt hw k q q' N 0 g g' x) ∧
      ∀ {t t' : Fin r → ℤ} {q q' p p' : ℕ → ℤ} {g : ℤ} (hs : M.IsCutShift i t q q' g)
        (hs' : M.IsCutShift i t' p p' g) {pos pos' : ℕ} {P : ℕ ⊕ ℕ},
        (pos < 2 * (M.point i).1 ∧ pos' = pos ∨ 2 * (M.point i).1 < pos ∧ pos' = pos + 2) ∧
            p (M.point i).1 = q (M.point i).1 ∧ p' (M.point i).1 = q' (M.point i).1 ∨
          pos = 2 * (M.point i).1 ∧ pos' = pos ∧ (∃ x, P = Sum.inl x) ∧
            p (M.point i).1 = q (M.point i).1 + 2 ∧ p' (M.point i).1 = q' (M.point i).1 →
        ∀ {f : M.colourArrow k t (Function.update m i N) ⟶
            M.colourArrow k t' (Function.update m i N)}
          {D : h.bandArrow hw k q q' N 0 g ⟶ h.bandArrow hw k p p' N 0 g},
          IsPointDot pos P f → IsPointDot pos' P D →
            f ≫ θ t' p p' g hs' = θ t q q' g hs ≫ D := by
  obtain ⟨G, θ, hG, hlift, hmid, hoff, hlow⟩ := (h.colour N).exists_siteIso k
  have hsite : ∀ {t q q' g}, M.IsCutShift i t q q' g → M.IsSiteShift i t q q' g :=
    fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, by omega⟩
  have eT : ∀ q q' g, M.siteTower (Function.update m i N) i P₀ q q' g [] =
      M.siteTower (Function.update m i N) i P₀ q q' g (M.levelBand i P₀ N w 0) := fun q q' g => by
    rw [M.levelBand_zero]
  have hT : ∀ q q' g,
      towerAfter u.length (M.siteTower (Function.update m i N) i P₀ q q' g []) = v.length :=
    fun q q' g => by
    rw [eT]
    exact (h.colour N).towerAfter_siteTower q q' g (h.isSiteWord_levelBand hw N 0)
  refine ⟨fun t q q' g hs => θ t q q' g (hsite hs) (M.towerAfter_colourTower _ _) (hT q q' g) ≫
    eqToHom (towerArrow_congr (eT q q' g) _ _), fun t q q' g hs => ?_, ?_, ?_⟩
  · obtain ⟨hiso, hl⟩ := hlift t q q' g (hsite hs) (M.towerAfter_colourTower _ _) (hT q q' g)
    have hwin : IsWindowIso (2 * (M.point i).1) 1 3
        (θ t q q' g (hsite hs) (M.towerAfter_colourTower _ _) (hT q q' g)) :=
      ⟨_, _, _, _, _, _, _, rfl, rfl, hG _ _ _ _ _, hl⟩
    refine ⟨inferInstance, ?_⟩
    have := hwin.conj_eqToHom rfl (eT q q' g)
    simpa using this (M.towerAfter_colourTower _ _)
      ((h.colour N).towerAfter_siteTower q q' g (h.isSiteWord_levelBand hw N 0))
  · intro t t' q q' g g' hs hs' e x hx f hf
    subst e
    have hD : IsPointDot (2 * (M.point i).1 + 1)
        (Sum.inl (M.siteOffset (Function.update m i N) i P₀ + x))
        (h.bandDotAt hw k q q' N 0 g (g + 2) x) :=
      ⟨_, _, _, _, _, _, _, isPointAt_below hx, h.isLift_bandDotAt hw hx⟩
    have key := hmid (hsite hs) (hsite hs') hf (IsPointDot.eqToHom_conj hD (eT q q' g)
      (eT q q' (g + 2)).symm (hT q q' g) (hT q q' (g + 2)))
    rw [reassoc_of% key]
    simp
  · intro t t' q q' p p' g hs hs' pos pos' P hpos f D hf hD
    have hD' := IsPointDot.eqToHom_conj hD (eT q q' g) (eT p p' g).symm (hT q q' g) (hT p p' g)
    rcases hpos with ⟨hpos, ep, ep'⟩ | ⟨rfl, rfl, ⟨x, rfl⟩, ep, ep'⟩
    · rw [reassoc_of% hoff (hsite hs) (hsite hs') ep ep' hpos hf hD']
      simp
    · rw [reassoc_of% hlow (hsite hs) (hsite hs') ep ep' hf hD']
      simp

include hw

/-- The marked strand of a parallel is that of a free parallel at the level without a band, its
place counted from the band. -/
theorem markedStrand_ringPlace {N x b : ℕ} (hN : x + 1 + b = N) :
    M.markedStrand (Function.update m i N) i (M.ringPlace i P₀ 0 x b) =
      M.siteOffset (Function.update m i N) i P₀ + M.parallelStrand i P₀ N w 0 x := by
  obtain ⟨e, -⟩ := h.bundles_colour hw N
  have hle : M.siteOffset (Function.update m i N) i P₀ ≤
      M.siteOffset (Function.update m i N) i (P₀ + 1) := by
    simp [siteOffset, List.take_add_one]
  change M.siteOffset _ i (M.point i).2 + (if M.runsUp (M.point i) then
    M.ringPlace i P₀ 0 x b else Function.update m i N i - 1 - M.ringPlace i P₀ 0 x b) = _
  unfold parallelStrand ringPlace isMirrored
  rw [markOffset] at e
  rcases h.mark with hm | hm <;> cases M.runsUp (M.point i) <;>
    simp [hm] at e ⊢ <;> omega

/-- **A generator at the level without a band is that of the cables**, up to a unit, the places
counted from the band; a dot if it is the dot at the bottom end of its parallel. -/
theorem eqUpToUnit_levelZeroGen (d : DottedTLGen) {x b x' b' N N' : ℕ} {m₁ m₂ : Fin r → ℕ}
    (e₁ : m₁ = Function.update m i N) (e₂ : m₂ = Function.update m i N') {t t' : Fin r → ℤ}
    {g₀ s s' : ℤ} (hs : M.IsCutShift i t q q' (g₀ - s))
    (_ : x' = bif M.isMirrored i P₀ then b else x) (_ : b' = bif M.isMirrored i P₀ then x else b)
    (hn : x + d.dom + b = N) (hm : x + d.cod + b = N') (hd : d.degree = s - s')
    {θ : M.colourArrow k t m₁ ⟶ h.bandLevel hw k q q' g₀ 0 s N}
    {θ' : M.colourArrow k t' m₂ ⟶ h.bandLevel hw k q q' g₀ 0 s' N'}
    (hθ : IsWindowIso (2 * (M.point i).1) 1 3 θ) (hθ' : IsWindowIso (2 * (M.point i).1) 1 3 θ')
    {f : M.colourArrow k t m₁ ⟶ M.colourArrow k t' m₂}
    (hdot : d = .dot → IsPointDot (2 * (M.point i).1)
        (Sum.inl (M.siteOffset m₁ i P₀ + M.parallelStrand i P₀ N w 0 x)) f →
      EqUpToUnit k (f ≫ θ') (θ ≫ h.levelGen hw k q q' g₀ 0 d x b hn hm hd))
    (hf : M.IsGenMap d i x' t t' m₁ m₂ f) :
    EqUpToUnit k (f ≫ θ') (θ ≫ h.levelGen hw k q q' g₀ 0 d x b hn hm hd) := by
  subst e₁ e₂
  rename_i ha hb
  have ha' : x' = M.ringPlace i P₀ 0 x b := by
    rw [ha, ringPlace]
    cases M.isMirrored i P₀ <;> simp
  subst ha'
  rcases d with ⟨⟩ | _ | _
  · obtain rfl : N' = N := by simp only [DottedTLGen.dom, DottedTLGen.cod] at hn hm; omega
    have hp := IsDotMap.isPointDot hf
    rw [h.markedStrand_ringPlace hw (show x + 1 + b = N' from hn)] at hp
    exact hdot rfl hp
  · obtain rfl : s' = s := by simp only [DottedTLGen.degree] at hd; omega
    obtain rfl : t' = t := hf.2.1
    exact h.eqUpToUnit_levelCup_annulus hw hs hθ hθ' hf
      (h.isLevelCup_levelGen_cup hw (Nat.zero_le _) hn hm hd)
  · obtain rfl : s' = s := by simp only [DottedTLGen.degree] at hd; omega
    obtain rfl : t = t' := hf.2.1
    exact h.eqUpToUnit_levelCap_annulus hw hs hθ' hθ hf
      (h.isLevelCap_levelGen_cap hw (Nat.zero_le _) hn hm hd)

end IsBandSite

variable {u v : List Bool} {n : ℕ} {T : FramedTangle (n + 1) u v} {M : TangleMarking T}

/-- **A level on the line of a satellite functor**, of the same tangle or another one between the
same points: where the given identifications with the cables carry the generators at the level
to those of the cables up to units, their stages of the line do so too. -/
theorem IsSatelliteAt.exists_levelLine {T' : FramedTangle (n + 1) u v} {M' : TangleMarking T'}
    {Φ : (Fin (n + 1) → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length)}
    {e : ∀ t m, Φ.obj (powerTuple k t m) ≅ M'.cableObj k t m} (he : M'.IsSatelliteAt Φ e)
    {i : Fin (n + 1)} {μ : Fin n → ℕ} {m : Fin (n + 1) → ℕ} {a P₀ w : ℕ}
    (h : M.IsBandSite m i a P₀) (hw : (M.siteLevel m i)[M.besidePlace i P₀]? = some w) (j : ℕ)
    {t : Fin n → ℤ} {q q' : ℕ → ℤ} {g₀ : ℤ}
    (θ : ∀ s N, M'.colourArrow k (i.insertNth s t) (i.insertNth N μ) ≅
      h.bandLevel hw k q q' g₀ j s N)
    (hG : ∀ (g : DottedTLGen) {x b x' b' : ℕ} {s s' : ℤ} {N N' : ℕ}
      (_ : x' = bif M.isMirrored i P₀ then b else x) (_ : b' = bif M.isMirrored i P₀ then x else b)
      (hn : x + g.dom + b = N) (hm : x + g.cod + b = N') (hd : g.degree = s - s')
      (f : M'.colourArrow k (i.insertNth s t) (i.insertNth N μ) ⟶
        M'.colourArrow k (i.insertNth s' t) (i.insertNth N' μ)),
      M'.IsGenMap g i x' (i.insertNth s t) (i.insertNth s' t) (i.insertNth N μ)
          (i.insertNth N' μ) f →
        EqUpToUnit k (f ≫ (θ s' N').hom)
          ((θ s N).hom ≫ h.levelGen hw k q q' g₀ j g x b hn hm hd))
    {N N' : ℕ} {s s' : ℤ} (g : DottedTLGen) {x b x' b' : ℕ}
    (ha : x' = bif M.isMirrored i P₀ then b else x) (hb : b' = bif M.isMirrored i P₀ then x else b)
    (hn : x + g.dom + b = N) (hm : x + g.cod + b = N') (hd : g.degree = s - s')
    (hn' : x' + g.dom + b' = N) (hm' : x' + g.cod + b' = N') :
    ∃ c : kˣ, (TangleBicat.homClasses k ⟨u.length⟩ ⟨v.length⟩ ⋙ Ind.yoneda).map
        (h.levelGen hw k q q' g₀ j g x b hn hm hd) ≫ (M'.stageIso e i t μ (θ s' N')).hom =
      (c : k) • ((M'.stageIso e i t μ (θ s N)).hom ≫
        (indLine i Φ t μ).map (ShiftedDottedTL.gen g x' b' hn' hm' hd)) :=
  he.exists_lineSquare i t μ g hn' hm' hd
    ((TangleBicat.homClasses k ⟨u.length⟩ ⟨v.length⟩).mapIso (θ s N))
    ((TangleBicat.homClasses k ⟨u.length⟩ ⟨v.length⟩).mapIso (θ s' N'))
    ((TangleBicat.homClasses k ⟨u.length⟩ ⟨v.length⟩).map
      (h.levelGen hw k q q' g₀ j g x b hn hm hd))
    fun f hf => hG g ha hb hn hm hd f hf

/-- **The level without a band on the line**, for identifications that are window isomorphisms
at the mark and pass the dots there. -/
theorem IsSatelliteAt.exists_levelZeroSquare
    {Φ : (Fin (n + 1) → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length)}
    {e : ∀ t m, Φ.obj (powerTuple k t m) ≅ M.cableObj k t m} (he : M.IsSatelliteAt Φ e)
    {i : Fin (n + 1)} {μ : Fin n → ℕ} {a P₀ w : ℕ}
    (h : M.IsBandSite (i.insertNth 0 μ) i a P₀)
    (hw : (M.siteLevel (i.insertNth 0 μ) i)[M.besidePlace i P₀]? = some w)
    {t : Fin n → ℤ} {q q' : ℕ → ℤ} {g₀ : ℤ}
    (hs : ∀ s, M.IsCutShift i (i.insertNth s t) q q' (g₀ - s))
    (θ : ∀ s N, M.colourArrow k (i.insertNth s t) (i.insertNth N μ) ≅
      h.bandLevel hw k q q' g₀ 0 s N)
    (hθ : ∀ s N, IsWindowIso (2 * (M.point i).1) 1 3 (θ s N).hom)
    (hdot : ∀ {s s' : ℤ} {N x : ℕ} (_ : x < N) (_ : s - s' = 2)
      (f : M.colourArrow k (i.insertNth s t) (i.insertNth N μ) ⟶
        M.colourArrow k (i.insertNth s' t) (i.insertNth N μ)),
      IsPointDot (2 * (M.point i).1)
          (Sum.inl (M.siteOffset (i.insertNth N μ) i P₀ + M.parallelStrand i P₀ N w 0 x)) f →
        f ≫ (θ s' N).hom = (θ s N).hom ≫
          h.bandDotAt hw k q q' N 0 (g₀ - s) (g₀ - s') (M.parallelStrand i P₀ N w 0 x))
    {N N' : ℕ} {s s' : ℤ} (g : DottedTLGen) {x b x' b' : ℕ}
    (ha : x' = bif M.isMirrored i P₀ then b else x) (hb : b' = bif M.isMirrored i P₀ then x else b)
    (hn : x + g.dom + b = N) (hm : x + g.cod + b = N') (hd : g.degree = s - s')
    (hn' : x' + g.dom + b' = N) (hm' : x' + g.cod + b' = N') :
    ∃ c : kˣ, (TangleBicat.homClasses k ⟨u.length⟩ ⟨v.length⟩ ⋙ Ind.yoneda).map
        (h.levelGen hw k q q' g₀ 0 g x b hn hm hd) ≫ (M.stageIso e i t μ (θ s' N')).hom =
      (c : k) • ((M.stageIso e i t μ (θ s N)).hom ≫
        (indLine i Φ t μ).map (ShiftedDottedTL.gen g x' b' hn' hm' hd)) := by
  refine he.exists_levelLine h hw 0 θ (fun g x b x' b' s s' N N' ha hb hn hm hd f hf => ?_)
    g ha hb hn hm hd hn' hm'
  refine h.eqUpToUnit_levelZeroGen hw g (by simp) (by simp) (hs s) ha hb hn hm hd (hθ s N)
    (hθ s' N') (fun hg hp => ?_) hf
  subst hg
  obtain rfl : N' = N := by simp only [DottedTLGen.dom, DottedTLGen.cod] at hn hm; omega
  rw [h.levelGen_dot hw]
  exact ⟨1, by
    rw [Units.val_one, one_smul]
    exact hdot (by simp only [DottedTLGen.dom] at hn; omega) hd.symm f hp⟩

end TangleMarking

end FoamCat

end
