/-
The stages of a half of the Kirby colour as a sequence that climbs two strands at a time.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.ColouredStages
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.StrideColimit

/-!
# A half of the Kirby colour by the number of strands

The value at `ω_p`, at a parameter, is the colimit of the values at the tensor powers `q^(-n) cⁿ`
with `n` of the parity of `p`, along the symmetrised dotted cups.

## Main definitions

* `FoamCat.strandPower`, `FoamCat.strandStep`: the stage of `n` strands and its step.
* `FoamCat.strandStage`: the map from the stage of `n` strands.

## Main results

* `FoamCat.isStrideColimit_strandStage`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents

namespace FoamCat

variable {k : Type} [Field k] [CharZero k] {J : Type*} [Category J] {D : Type 1} [Category.{0} D]
  {G : ShiftedDottedTL k ⥤ J ⥤ D} {Θ : AnnularColour k ⥤ J ⥤ Ind D}
  (α : colourEmbedding k ⋙ Θ ≅ G ⋙ (Functor.whiskeringRight _ _ _).obj Ind.yoneda)

/-- The tensor power `q^(-n) cⁿ`. -/
abbrev strandPower (k : Type) [CommRing k] (n : ℕ) : ShiftedDottedTL k :=
  ShiftedDottedTL.obj k (-(n : ℤ)) n

/-- The symmetrised dotted cup from `q^(-n) cⁿ` to `q^(-n-2) cⁿ⁺²`. -/
def strandStep (k : Type) [Field k] (n : ℕ) :
    strandPower k n ⟶ strandPower k (n + 2) :=
  dottedSymmetrizer k _ n ≫ ShiftedDottedTL.dottedCup n (by push_cast; ring) ≫
    dottedSymmetrizer k _ (n + 2)

/-- The map from the stage of `n` strands to the value at the half with their parity. -/
def strandStage {p : ℕ} (hp : p < 2) (x : J) (n : ℕ) (h : n % 2 = p % 2) :
    Ind.yoneda.obj ((G.obj (strandPower k n)).obj x) ⟶ (Θ.obj (kirbyColourPart k p)).obj x :=
  eqToHom (by
    have e : n = p + 2 * (n / 2) := by omega
    rw [Functor.comp_obj, stagePower, strandPower, ← e]) ≫ (kirbyStage α p (n / 2)).app x

/-- The stage of `p + 2j` strands is the `j`-th stage. -/
theorem strandStage_eq {p : ℕ} (hp : p < 2) (x : J) (j : ℕ) (h : (p + 2 * j) % 2 = p % 2) :
    strandStage α hp x (p + 2 * j) h = (kirbyStage α p j).app x := by
  have key : ∀ (l : ℕ) (hl : l = j) (e : Ind.yoneda.obj ((G.obj (stagePower k p j)).obj x) =
      Ind.yoneda.obj ((G.obj (stagePower k p l)).obj x)),
      eqToHom e ≫ (kirbyStage α p l).app x = (kirbyStage α p j).app x := by
    rintro l rfl e
    exact Category.id_comp _
  exact key _ (by omega) _

omit [Category J] in
/-- A number of the parity of `p` is `p` and twice another. -/
theorem exists_eq_add_two_mul {p n : ℕ} (hp : p < 2) (h : n % 2 = p % 2) :
    ∃ j, n = p + 2 * j :=
  ⟨n / 2, by omega⟩

/-- The step of the Kirby system, between the projections from the tensor powers. -/
theorem strandStep_comp_proj (t s : ℤ) (n : ℕ) (h : t - s = 2) :
    (Mat_.embedding (ShiftedDottedTL k) ⋙ toKaroubi _).map
        (dottedSymmetrizer k t n ≫ ShiftedDottedTL.dottedCup n h ≫
          dottedSymmetrizer k s (n + 2)) ≫ symPowerProj s (n + 2) =
      symPowerProj t n ≫ symPowerStep n h := by
  refine Karoubi.Hom.ext ?_
  have idem (u : ℤ) (l : ℕ) : dottedSymmetrizer k u l ≫ dottedSymmetrizer k u l =
      dottedSymmetrizer k u l := isIdempotentElem_dottedSymmetrizer k u l
  change (Mat_.embedding _).map
      (dottedSymmetrizer k t n ≫ ShiftedDottedTL.dottedCup n h ≫ dottedSymmetrizer k s (n + 2)) ≫
        (Mat_.embedding _).map (dottedSymmetrizer k s (n + 2)) =
    (Mat_.embedding _).map (dottedSymmetrizer k t n) ≫ (Mat_.embedding _).map
      (dottedSymmetrizer k t n ≫ ShiftedDottedTL.dottedCup n h ≫ dottedSymmetrizer k s (n + 2))
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg _ (by simp only [Category.assoc, idem, reassoc_of% (idem t n)])

/-- The step through the inclusion of the symmetric power. -/
theorem symPowerStep_comp_incl (t s : ℤ) (n : ℕ) (h : t - s = 2) :
    symPowerStep (k := k) n h ≫ symPowerIncl s (n + 2) =
      symPowerIncl t n ≫ (Mat_.embedding (ShiftedDottedTL k) ⋙ toKaroubi _).map
        (dottedSymmetrizer k t n ≫ ShiftedDottedTL.dottedCup n h ≫
          dottedSymmetrizer k s (n + 2)) := by
  refine Karoubi.Hom.ext ?_
  have idem (u : ℤ) (l : ℕ) : dottedSymmetrizer k u l ≫ dottedSymmetrizer k u l =
      dottedSymmetrizer k u l := isIdempotentElem_dottedSymmetrizer k u l
  change (Mat_.embedding _).map
      (dottedSymmetrizer k t n ≫ ShiftedDottedTL.dottedCup n h ≫ dottedSymmetrizer k s (n + 2)) ≫
        (Mat_.embedding _).map (dottedSymmetrizer k s (n + 2)) =
    (Mat_.embedding _).map (dottedSymmetrizer k t n) ≫ (Mat_.embedding _).map
      (dottedSymmetrizer k t n ≫ ShiftedDottedTL.dottedCup n h ≫ dottedSymmetrizer k s (n + 2))
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg _ (by simp only [Category.assoc, idem, reassoc_of% (idem t n)])

variable {p : ℕ} (hp : p < 2) (x : J)

/-- Maps that commute with the steps absorb the symmetrisers. -/
theorem symmetrizer_comp_of_step {Z : Ind D}
    (h : ∀ n, n % 2 = p % 2 → (Ind.yoneda.obj ((G.obj (strandPower k n)).obj x) ⟶ Z))
    (hc : ∀ n (hn : n % 2 = p % 2),
      Ind.yoneda.map ((G.map (strandStep k n)).app x) ≫ h (n + 2) (by omega) = h n hn)
    (n : ℕ) (hn : n % 2 = p % 2) :
    Ind.yoneda.map ((G.map (dottedSymmetrizer k _ n)).app x) ≫ h n hn = h n hn := by
  have idem : dottedSymmetrizer k (-(n : ℤ)) n ≫ strandStep k n = strandStep k n := by
    rw [strandStep, ← Category.assoc]
    exact congrArg (· ≫ _) (isIdempotentElem_dottedSymmetrizer k _ _)
  rw [← hc n hn, ← Functor.map_comp_assoc, ← NatTrans.comp_app, ← G.map_comp, idem]

/-- The maps from the stages commute with the steps. -/
theorem strandStep_comp_strandStage (n : ℕ) (h : n % 2 = p % 2) :
    Ind.yoneda.map ((G.map (strandStep k n)).app x) ≫ strandStage α hp x (n + 2) (by omega) =
      strandStage α hp x n h := by
  obtain ⟨j, rfl⟩ := exists_eq_add_two_mul hp h
  rw [strandStage_eq]
  erw [strandStage_eq α hp x (j + 1)]
  simp only [kirbyStage, NatTrans.comp_app]
  have hnat := congrArg (fun f => NatTrans.app f x) (α.inv.naturality (strandStep k (p + 2 * j)))
  simp only [NatTrans.comp_app] at hnat
  erw [reassoc_of% hnat]
  refine congrArg ((α.inv.app _).app x ≫ ·) ?_
  simp only [← NatTrans.comp_app, ← Θ.map_comp]
  refine congrArg (fun f => (Θ.map f).app x) ?_
  simp only [colourEmbedding, stageProjection, Functor.comp_map]
  erw [← Functor.map_comp_assoc]
  erw [strandStep_comp_proj]
  erw [Functor.map_comp_assoc]
  refine congrArg (_ ≫ ·) ?_
  have hw := colimit.w (kirbySystem k p ⋙ Ind.yoneda) (homOfLE (Nat.le_succ j))
  rw [Functor.comp_map, kirbySystem_map_succ p j (by push_cast; ring)] at hw
  exact hw

variable [PreservesColimitsOfShape ℕ Θ]

/-- **The value at a half of the Kirby colour is the colimit of the stages of its parity.** -/
theorem isStrideColimit_strandStage :
    IsStrideColimit (P := fun n => Ind.yoneda.obj ((G.obj (strandPower k n)).obj x))
      (fun n => Ind.yoneda.map ((G.map (strandStep k n)).app x)) p (strandStage α hp x) where
  w := strandStep_comp_strandStage α hp x
  hom_ext {Z f g} h := kirbyStage_hom_ext α fun j => by
    have := h (p + 2 * j) (by omega)
    rwa [strandStage_eq] at this
  exists_desc {Z} h hc := by
    let H := Ind.yoneda ⋙ Θ ⋙ (evaluation J (Ind D)).obj x
    let a : (Mat_.embedding (ShiftedDottedTL k) ⋙ toKaroubi _) ⋙ H ≅
        (G ⋙ (evaluation J D).obj x) ⋙ Ind.yoneda :=
      Functor.isoWhiskerRight α ((evaluation J (Ind D)).obj x)
    let q (j : ℕ) : H.obj (symPower k (-((p + 2 * j : ℕ) : ℤ)) (p + 2 * j)) ⟶ Z :=
      H.map (symPowerIncl _ _) ≫ a.hom.app _ ≫ h (p + 2 * j) (by omega)
    have hq : ∀ j, (kirbySystem k p ⋙ H).map (homOfLE (Nat.le_succ j)) ≫ q (j + 1) = q j := by
      intro j
      have e := hc (p + 2 * j) (by omega)
      simp only [q]
      rw [← e, Functor.comp_map, kirbySystem_map_succ p j (by push_cast; ring)]
      erw [← H.map_comp_assoc]
      erw [show symPowerStep (k := k) (p + 2 * j) _ ≫
          symPowerIncl (-((p + 2 * (j + 1) : ℕ) : ℤ)) (p + 2 * j + 2) =
        symPowerIncl _ _ ≫ (Mat_.embedding (ShiftedDottedTL k) ⋙ toKaroubi _).map
          (strandStep k (p + 2 * j)) from symPowerStep_comp_incl _ _ _ _]
      erw [H.map_comp_assoc]
      erw [a.hom.naturality_assoc (strandStep k (p + 2 * j))]
      rfl
    let s : Cocone (kirbySystem k p ⋙ H) :=
      ⟨Z, NatTrans.ofSequence q fun j => (hq j).trans (Category.comp_id _).symm⟩
    let hs := isColimitOfPreserves (Θ ⋙ (evaluation J (Ind D)).obj x)
      (colimit.isColimit (kirbySystem k p ⋙ Ind.yoneda))
    refine ⟨hs.desc s, fun n hn => ?_⟩
    obtain ⟨j, rfl⟩ := exists_eq_add_two_mul hp hn
    rw [strandStage_eq]
    erw [kirbyStage_app_comp α p j x]
    erw [hs.fac s j]
    simp only [s, q]
    erw [reassoc_of% map_proj_comp_map_incl Ind.yoneda a
      (-((p + 2 * j : ℕ) : ℤ)) (p + 2 * j)]
    exact symmetrizer_comp_of_step x h hc _ (by omega)

end FoamCat
