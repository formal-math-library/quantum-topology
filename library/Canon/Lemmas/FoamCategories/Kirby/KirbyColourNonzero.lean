import Canon.FoamCategories.Kirby.KirbyColour
import Canon.Lemmas.FoamCategories.Kirby.PolValues
import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# The Kirby colour is not zero

The composites of the transition maps `U` of the Kirby colour are nonzero in the dotted
Temperley–Lieb category, as the signed count of the polynomial representation detects them. Hence
neither half of the colour, nor the colour, is a zero ind-object.

## Main results

* `FoamCat.kirbySystem_map_ne_zero`: no composite of transition maps from the first term vanishes.
* `FoamCat.not_isZero_kirbyColourPart`, `FoamCat.not_isZero_kirbyColour`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace FoamCat.Indization

variable {C : Type*} [Category.{0} C] [HasZeroMorphisms C]

/-- If all maps from the first term of a sequence to its ind-colimit agree, then a composite of
its maps from the first term vanishes. -/
theorem exists_map_eq_zero (F : ℕ ⥤ C)
    (h : ∀ u v : Ind.yoneda.obj (F.obj 0) ⟶ colimit (F ⋙ Ind.yoneda), u = v) :
    ∃ (i : ℕ) (f : 0 ⟶ i), F.map f = 0 := by
  let E : Ind C ⥤ Type := Ind.inclusion C ⋙ (evaluation Cᵒᵖ Type).obj (.op (F.obj 0))
  let e := Functor.isoWhiskerRight Ind.yonedaCompInclusion
    ((evaluation Cᵒᵖ Type).obj (.op (F.obj 0)))
  let u : E.obj (Ind.yoneda.obj (F.obj 0)) := e.inv.app (F.obj 0) (𝟙 _)
  let z : E.obj (Ind.yoneda.obj (F.obj 0)) := e.inv.app (F.obj 0) (0 : F.obj 0 ⟶ F.obj 0)
  have hz : E.map (Ind.yoneda.map (0 : F.obj 0 ⟶ F.obj 0)) u = z := by
    have := ConcreteCategory.congr_hom (e.inv.naturality (0 : F.obj 0 ⟶ F.obj 0)) (𝟙 (F.obj 0))
    refine this.symm.trans (congrArg (e.inv.app (F.obj 0)) ?_)
    exact Category.id_comp _
  have hι : E.map (colimit.ι (F ⋙ Ind.yoneda) 0) u = E.map (colimit.ι (F ⋙ Ind.yoneda) 0) z := by
    conv_lhs => rw [h (colimit.ι (F ⋙ Ind.yoneda) 0)
      (Ind.yoneda.map (0 : F.obj 0 ⟶ F.obj 0) ≫ colimit.ι (F ⋙ Ind.yoneda) 0)]
    rw [← hz, Functor.map_comp]
    rfl
  obtain ⟨i, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff'
    (isColimitOfPreserves E (colimit.isColimit (F ⋙ Ind.yoneda))) (i := 0) u z).1 hι
  refine ⟨i, f, ?_⟩
  have hu := ConcreteCategory.congr_hom (e.inv.naturality (F.map f)) (𝟙 (F.obj 0))
  have hv := ConcreteCategory.congr_hom (e.inv.naturality (F.map f)) (0 : F.obj 0 ⟶ F.obj 0)
  have := congrArg (e.hom.app (F.obj i)) ((hu.trans hf).trans hv.symm)
  simpa using this

end FoamCat.Indization

namespace FoamCat

/-- A ring homomorphism that respects the scalars carries one symmetriser to the other. -/
theorem Kirby.TLElements.ringHom_symmetrizer {A B : Type*} [Ring A] [Ring B] (k : Type*) [Field k]
    [Algebra k A] [Algebra k B] {n : ℕ} {e : Fin n → A} {e' : Fin n → B} (he : TLElements e)
    (he' : TLElements e') (φ : A →+* B) (hk : ∀ (c : k) x, φ (c • x) = c • φ x)
    (hφ : ∀ i, φ (e i) = e' i) : φ (he.symmetrizer k) = he'.symmetrizer k := by
  have h : (φ : A →* B).comp he.permHom = he'.permHom := he'.permHom_unique _ fun i => by
    simp [he.permHom_swap, hφ]
  rw [TLElements.symmetrizer, TLElements.symmetrizer, hk, map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun w _ => DFunLike.congr_fun h w)

variable {k : Type} [Field k] [CharZero k]

omit [CharZero k] in
/-- The dotted cup of the transition maps is the one of the polynomial representation. -/
theorem dottedCup_val {t s : ℤ} (n : ℕ) (h : t - s = 2) :
    (ShiftedDottedTL.dottedCup (k := k) n h).1 = DottedTL.lastDottedCup n :=
  (DottedTL.dot_slide_cup (n := n) (m := n + 2) (a := n) (b := 0) rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl).symm

/-- The signed count of a vector of the polynomial representation on `n` strands. -/
def DottedTL.count (n r : ℕ) : (DottedTL.pol k).obj (DottedTL.obj k n) →ₗ[k] k :=
  Kirby.Pol.signedCount k r ∘ₗ DottedTL.flat n

/-- The symmetriser does not change the signed count. -/
theorem count_dottedSymmetrizer (t : ℤ) : ∀ (n r : ℕ)
    (f : (DottedTL.pol k).obj (DottedTL.obj k n)),
    DottedTL.count n r ((DottedTL.pol k).map (dottedSymmetrizer k t n).1 f) =
      DottedTL.count n r f
  | 0, r, f => by
    change DottedTL.count 0 r ((DottedTL.pol k).map (𝟙 (DottedTL.obj k 0)) f) = _
    rw [CategoryTheory.Functor.map_id]
    rfl
  | n + 1, r, f => by
    have hval : (dottedSymmetrizer k t (n + 1)).1 =
        ((DottedTL.dottedTLTwo k n).symmetrizer k : End (DottedTL.obj k (n + 1))) :=
      (ShiftedDottedTL.tlElements_turnback t).ringHom_symmetrizer k
        (DottedTL.dottedTLTwo k n).toTLElements
        (ShiftedDottedTL.endVal t (n + 1)).toRingHom (fun _ _ => rfl) fun _ => rfl
    rw [hval]
    change Kirby.Pol.signedCount k r (DottedTL.flat (n + 1) _) = _
    rw [DottedTL.flat_symmetrizer, Kirby.Pol.signedCount_symmetrizer]
    rfl

/-- A transition map raises the degree of the signed count by two and changes its sign. -/
theorem count_transition {t s : ℤ} (n r : ℕ) (h : t - s = 2)
    (f : (DottedTL.pol k).obj (DottedTL.obj k n)) :
    DottedTL.count (n + 2) (r + 2) ((DottedTL.pol k).map
      (dottedSymmetrizer k t n ≫ ShiftedDottedTL.dottedCup n h ≫
        dottedSymmetrizer k s (n + 2)).1 f) = -DottedTL.count n r f := by
  change DottedTL.count (n + 2) (r + 2) ((DottedTL.pol k).map
      ((dottedSymmetrizer k t n).1 ≫ (ShiftedDottedTL.dottedCup n h).1 ≫
        (dottedSymmetrizer k s (n + 2)).1) f) = _
  rw [Functor.map_comp, Functor.map_comp, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, count_dottedSymmetrizer, dottedCup_val,
    ← count_dottedSymmetrizer t n r f]
  change Kirby.Pol.signedCount k (r + 2) (DottedTL.flat (n + 1 + 1) _) = _
  rw [DottedTL.flat_dottedCup, Kirby.Pol.signedCount_dottedCup]
  rfl

/-- The composite of the first `i` transition maps multiplies the signed count by `(-1) ^ i`. -/
theorem count_kirbySystem (m i : ℕ) :
    ∃ g : ShiftedDottedTL.obj k (-((m + 2 * 0 : ℕ) : ℤ)) (m + 2 * 0) ⟶
        ShiftedDottedTL.obj k (-((m + 2 * i : ℕ) : ℤ)) (m + 2 * i),
      ((kirbySystem k m).map (homOfLE (Nat.zero_le i))).f = (Mat_.embedding _).map g ∧
      ∀ f, DottedTL.count (m + 2 * i) (2 * i) ((DottedTL.pol k).map g.1 f) =
        (-1 : k) ^ i * DottedTL.count m 0 f := by
  induction i with
  | zero =>
    refine ⟨dottedSymmetrizer k _ _, ?_, fun f => ?_⟩
    · rw [Subsingleton.elim (homOfLE (Nat.zero_le 0)) (𝟙 0), CategoryTheory.Functor.map_id]
      rfl
    · rw [pow_zero, one_mul]
      exact count_dottedSymmetrizer _ _ _ f
  | succ i ih =>
    obtain ⟨g, hg, hc⟩ := ih
    let u := dottedSymmetrizer k (-((m + 2 * i : ℕ) : ℤ)) (m + 2 * i) ≫
      ShiftedDottedTL.dottedCup (s := -((m + 2 * (i + 1) : ℕ) : ℤ)) (m + 2 * i)
        (by push_cast; ring) ≫ dottedSymmetrizer k _ (m + 2 * i + 2)
    refine ⟨g ≫ u, ?_, fun f => ?_⟩
    · rw [← homOfLE_comp (Nat.zero_le i) (Nat.le_add_right i 1), Functor.map_comp,
        Idempotents.Karoubi.comp_f, hg, Functor.map_comp]
      refine congrArg _ ?_
      exact congrArg Idempotents.Karoubi.Hom.f (Functor.ofSequence_map_homOfLE_succ
        (X := fun i : ℕ => symPower k (-((m + 2 * i : ℕ) : ℤ)) (m + 2 * i))
        (fun i => symPowerStep (m + 2 * i) (by push_cast; ring)) i)
    · change DottedTL.count _ _ ((DottedTL.pol k).map (g.1 ≫ u.1) f) = _
      rw [Functor.map_comp, ConcreteCategory.comp_apply]
      refine (count_transition (m + 2 * i) (2 * i) _ _).trans ?_
      rw [hc, pow_succ]
      ring

/-- No composite of transition maps from the first term vanishes. -/
theorem kirbySystem_map_ne_zero (m i : ℕ) (f : 0 ⟶ i) : (kirbySystem k m).map f ≠ 0 := by
  intro h
  obtain ⟨g, hg, hc⟩ := count_kirbySystem (k := k) m i
  rw [Subsingleton.elim (homOfLE (Nat.zero_le i)) f, h,
    Idempotents.Karoubi.hom_eq_zero_iff.1 rfl] at hg
  have g0 : g = 0 := (Mat_.embedding _).map_injective <| by
    rw [Functor.map_zero]
    exact hg.symm
  obtain ⟨f₀, hf₀⟩ := (DottedTL.flat_bijective (k := k) m).2
    fun s => if Kirby.Pol.weight s = 0 then 1 else 0
  have hone : DottedTL.count m 0 f₀ = 1 := by
    change Kirby.Pol.signedCount k 0 _ = _
    rw [hf₀, Kirby.Pol.signedCount_unit]
  have := hc f₀
  rw [g0, hone, mul_one] at this
  change DottedTL.count _ _ ((DottedTL.pol k).map 0 f₀) = _ at this
  rw [Functor.map_zero] at this
  exact pow_ne_zero i (neg_ne_zero.2 one_ne_zero) (this.symm.trans (map_zero _))

variable (k)

/-- Two maps from the first symmetric power to `ω_m` differ for some choice. -/
theorem exists_ne_kirbyColourPart (m : ℕ) :
    ∃ u v : Ind.yoneda.obj ((kirbySystem k m).obj 0) ⟶ kirbyColourPart k m, u ≠ v := by
  by_contra! h
  obtain ⟨i, f, hf⟩ := Indization.exists_map_eq_zero (kirbySystem k m) h
  exact kirbySystem_map_ne_zero m i f hf

/-- A half of the Kirby colour is not zero. -/
theorem not_isZero_kirbyColourPart (m : ℕ) : ¬ IsZero (kirbyColourPart k m) := fun hL =>
  let ⟨_, _, h⟩ := exists_ne_kirbyColourPart k m
  h (hL.eq_of_tgt _ _)

/-- The Kirby colour is not zero. -/
theorem not_isZero_kirbyColour : ¬ IsZero (kirbyColour k) := by
  intro hω
  let G := kirbySystem k 1
  have key : ∀ {a b : ℕ} (f : a ⟶ b),
      Ind.yoneda.map (G.map f) ≫ Ind.yoneda.map (0 : G.obj b ⟶ (kirbySystem k 0).obj 0) =
        Ind.yoneda.map 0 := fun f => by rw [← Functor.map_comp, comp_zero]
  let c : Cocone (G ⋙ Ind.yoneda) :=
    { pt := kirbyColourPart k 0
      ι :=
        { app := fun j => Ind.yoneda.map (0 : G.obj j ⟶ (kirbySystem k 0).obj 0) ≫
            colimit.ι (kirbySystem k 0 ⋙ Ind.yoneda) 0
          naturality := fun _ _ f => by
            dsimp only [Functor.comp_map, Functor.const_obj_map]
            erw [Category.comp_id, ← Category.assoc, key] } }
  obtain ⟨u, v, huv⟩ := exists_ne_kirbyColourPart k 0
  apply huv
  have hd := coprod.inl_desc (𝟙 (kirbyColourPart k 0)) (colimit.desc _ c)
  have h := congrArg (· ≫ coprod.desc (𝟙 (kirbyColourPart k 0)) (colimit.desc _ c))
    (hω.eq_of_tgt (u ≫ coprod.inl) (v ≫ coprod.inl))
  erw [Category.assoc, Category.assoc, hd, Category.comp_id, Category.comp_id] at h
  exact h

end FoamCat
