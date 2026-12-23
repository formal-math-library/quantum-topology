import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.Twist

/-!
# Untwisting legs

If morphisms into `T₀`, with a differential twisted by `D`, map compatibly with composition to
morphisms into `T`, then legs to `T₀` that satisfy their twisted equations give legs to `T` that
satisfy their equations.

## Main definitions and results

* `InfinityCat.DGNerve.castHom`: morphisms along equalities of objects and degrees.
* `InfinityCat.DGNerve.Untwisting`: the compatible maps.
* `InfinityCat.DGNerve.Untwisting.exists_topCocone`: the cocone with apex `T`.
-/

universe w v u

open CategoryTheory Simplicial Opposite SSet

noncomputable section

namespace InfinityCat.DGNerve

open EnrichedDGCategory

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C]

/-- Morphisms along equalities of objects and degrees. -/
def castHom {U U' V V' : C} {n n' : ℤ} (hU : U = U') (hV : V = V') (hn : n = n') :
    (hom (k := k) U V).X n →ₗ[k] (hom (k := k) U' V').X n' := by
  subst hU hV hn
  exact LinearMap.id

/-- Reading along equalities gives a corresponding morphism. -/
theorem castHom_heq {U U' V V' : C} {n n' : ℤ} (hU : U = U') (hV : V = V') (hn : n = n')
    (x : (hom (k := k) U V).X n) : HEq (castHom hU hV hn x) x := by
  subst hU hV hn; rfl

/-- Reading a composite along equalities. -/
theorem castHom_comp {U U' W W' V V' : C} (hU : U = U') (hW : W = W') (hV : V = V') {p q n : ℤ}
    (h : p + q = n) (u : (hom (k := k) W V).X p) (l : (hom (k := k) U W).X q) :
    castHom hU hV rfl (comp (k := k) p q n h u l) =
      comp (k := k) p q n h (castHom hW hV rfl u) (castHom hU hW rfl l) := by
  subst hU hW hV; rfl

/-- Reading a twisted differential along equalities. -/
theorem castHom_twist {U U' V V' : C} (hU : U = U') (hV : V = V')
    {D : (hom (k := k) V V).X (-1)} {D' : (hom (k := k) V' V').X (-1)} (hD : HEq D D') (p p' : ℤ)
    (h : -1 + p = p') (x : (hom (k := k) U V).X p) :
    castHom hU hV rfl (twist D p p' h x) = twist D' p p' h (castHom hU hV rfl x) := by
  subst hU hV
  obtain rfl := eq_of_heq hD
  rfl

/-- Reading a differential along equalities. -/
theorem castHom_d {U U' V V' : C} (hU : U = U') (hV : V = V') (p p' : ℤ)
    (x : (hom (k := k) U V).X p) :
    castHom hU hV rfl (((hom (k := k) U V).d p p').hom x) =
      ((hom (k := k) U' V').d p p').hom (castHom hU hV rfl x) := by
  subst hU hV; rfl

/-- Compatible maps from morphisms into `T₀`, with differential twisted by `D`, to morphisms
into `T`. -/
structure Untwisting {T₀ : C} (D : (hom (k := k) T₀ T₀).X (-1)) (T : C) where
  /-- The maps. -/
  toHom (U : C) (n : ℤ) : (hom (k := k) U T₀).X n →ₗ[k] (hom (k := k) U T).X n
  toHom_comp {U W : C} (p q n : ℤ) (h : p + q = n) (u : (hom (k := k) W T₀).X p)
    (l : (hom (k := k) U W).X q) :
    toHom U n (comp (k := k) p q n h u l) = comp (k := k) p q n h (toHom W p u) l
  d_toHom {U : C} (p p' : ℤ) (h : -1 + p = p') (x : (hom (k := k) U T₀).X p) :
    ((hom (k := k) U T).d p p').hom (toHom U p x) = toHom U p' (twist D p p' h x)

namespace Untwisting

variable {K : SSet.{max u v}} {q : K ⟶ dgNerve k C} {T₀ T : C}
  {D : (hom (k := k) T₀ T₀).X (-1)} (Φ : Untwisting D T)
  {L : ∀ (a : ℕ) (κ : K _⦋a⦌), (hom (k := k) ((q.app (op ⦋a⦌) κ).obj 0) T₀).X (a : ℤ)}

/-- The untwisted legs. -/
abbrev legs (L : ∀ (a : ℕ) (κ : K _⦋a⦌),
      (hom (k := k) ((q.app (op ⦋a⦌) κ).obj 0) T₀).X (a : ℤ)) (a : ℕ) (κ : K _⦋a⦌) :
    (hom (k := k) ((q.app (op ⦋a⦌) κ).obj 0) T).X (a : ℤ) :=
  Φ.toHom _ _ (L a κ)

/-- On tuples ending at the new vertex the values of untwisted legs are untwisted. -/
theorem coneValue_legs {a m : ℕ} (κ : K _⦋a⦌) (i : Fin (a + 1)) (c : Fin m → Fin (a + 1 + 1))
    (hc : IsChain i.castSucc (Fin.last _) c) :
    castHom (topObj_castSucc T (q.app (op ⦋a⦌) κ) i) (topObj_last T (q.app (op ⦋a⦌) κ)) rfl
        (coneValue q (Φ.legs L) κ m i.castSucc (Fin.last _) c) =
      Φ.toHom _ _ (castHom (topObj_castSucc T₀ (q.app (op ⦋a⦌) κ) i)
        (topObj_last T₀ (q.app (op ⦋a⦌) κ)) rfl (coneValue q L κ m i.castSucc (Fin.last _) c)) := by
  by_cases hm : ∃ t, c t = Fin.last _
  · rw [coneValue_mem κ i c hm, coneValue_mem κ i c hm, map_zero, map_zero, map_zero]
  obtain ⟨e, rfl⟩ := exists_comp_castSucc_eq hm
  have key : ∀ {U U' : C} (hU : U = U') (y : (hom (k := k) U T₀).X (m : ℤ))
      (y' : (hom (k := k) U' T₀).X (m : ℤ)), HEq y y' → HEq (Φ.toHom U m y) (Φ.toHom U' m y') := by
    rintro U _ rfl y y' hy
    rw [eq_of_heq hy]
  refine eq_of_heq (((castHom_heq _ _ _ _).trans
    (coneValue_last κ i e (fun _ _ h => hc.mono h) hc.left_le)).trans ?_)
  refine key (obj_tupleFace q _ _ _ _ _) _ _ ?_
  exact ((castHom_heq _ _ _ _).trans (coneValue_last κ i e (fun _ _ h => hc.mono h) hc.left_le)).symm

/-- Legs satisfying their twisted equations give untwisted legs forming a cocone. -/
theorem exists_topCocone (hdeg : ∀ (a : ℕ) (κ : K _⦋a⦌), κ ∈ K.degenerate a → L a κ = 0)
    (heq : ∀ (a : ℕ) (κ : K _⦋a⦌), TwistEq (coneValue q L κ) (topEnd D (q.app (op ⦋a⦌) κ)) a 0
      (midChain a)) :
    ∃ c : TopCocone q T, ∀ (a : ℕ) (κ : K _⦋a⦌), HEq (c.leg κ) (Φ.legs L a κ) := by
  refine DGNerve.exists_topCocone (fun a κ h => by simp [legs, hdeg a κ h]) fun a κ => ?_
  have hU₀ : topObj T₀ (q.app (op ⦋a⦌) κ) (0 : Fin (a + 1 + 1)) = _ :=
    topObj_castSucc T₀ (q.app (op ⦋a⦌) κ) 0
  have hV₀ : topObj T₀ (q.app (op ⦋a⦌) κ) (Fin.last (a + 1)) = T₀ :=
    topObj_last T₀ (q.app (op ⦋a⦌) κ)
  have hU : topObj T (q.app (op ⦋a⦌) κ) (0 : Fin (a + 1 + 1)) = _ :=
    topObj_castSucc T (q.app (op ⦋a⦌) κ) 0
  have hV : topObj T (q.app (op ⦋a⦌) κ) (Fin.last (a + 1)) = T :=
    topObj_last T (q.app (op ⦋a⦌) κ)
  have hinj : ∀ {p : ℤ} {x y : (hom (k := k) (topObj T (q.app (op ⦋a⦌) κ) 0)
      (topObj T (q.app (op ⦋a⦌) κ) (Fin.last _))).X p},
      castHom hU hV rfl x = castHom hU hV rfl y → x = y := fun {p x y} h =>
    eq_of_heq ((castHom_heq _ _ _ x).symm.trans ((heq_of_eq h).trans (castHom_heq _ _ _ y)))
  have hleg : castHom hU hV rfl (coneValue q (Φ.legs L) κ a 0 (Fin.last _) (midChain a)) =
      Φ.toHom _ _ (castHom hU₀ hV₀ rfl (coneValue q L κ a 0 (Fin.last _) (midChain a))) :=
    Φ.coneValue_legs (L := L) κ 0 (midChain a) (isChain_midChain a)
  cases a with
  | zero =>
    have h0 : twist (topEnd D (q.app (op ⦋0⦌) κ)) ((0 : ℕ) : ℤ) (-1) (by simp)
        (coneValue q L κ 0 0 (Fin.last _) (midChain 0)) = 0 := heq 0 κ
    refine hinj ((castHom_d hU hV _ _ _).trans ?_)
    erw [hleg, Φ.d_toHom _ _ (by simp)]
    rw [← castHom_twist hU₀ hV₀ (D := topEnd D (q.app (op ⦋0⦌) κ)) (cast_heq _ _)]
    erw [h0]
    rw [map_zero, map_zero, map_zero]
  | succ a =>
    have h0 : twist (topEnd D (q.app (op ⦋a + 1⦌) κ)) ((a + 1 : ℕ) : ℤ) (a : ℤ) (by omega)
        (coneValue q L κ (a + 1) 0 (Fin.last _) (midChain (a + 1))) =
        rhs (coneValue q L κ) a 0 (Fin.last _) (midChain (a + 1)) := heq (a + 1) κ
    refine hinj ((castHom_d hU hV _ _ _).trans ?_)
    erw [hleg, Φ.d_toHom _ _ (by omega)]
    rw [← castHom_twist hU₀ hV₀ (D := topEnd D (q.app (op ⦋a + 1⦌) κ)) (cast_heq _ _)]
    erw [h0]
    unfold rhs
    simp only [map_sum, Units.smul_def, map_zsmul, map_sub]
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 2
    · exact (Φ.coneValue_legs κ 0 _ ((isChain_midChain (a + 1)).delete t)).symm
    · obtain ⟨w, hw⟩ : ∃ w : Fin (a + 1 + 1), midChain (a + 1) t = w.castSucc :=
        ⟨t.succ, Fin.ext rfl⟩
      obtain ⟨e, he⟩ := exists_comp_castSucc_eq (c := lowerPiece (midChain (a + 1)) t)
        fun ⟨s, hs⟩ => absurd (congrArg Fin.val hs)
          (show ¬ (s : ℕ) + 1 = a + 1 + 1 by have := s.isLt; have := t.isLt; omega)
      have hu : IsChain (midChain (a + 1) t) (Fin.last _) (upperPiece (midChain (a + 1)) t) :=
        (isChain_midChain (a + 1)).upper t
      unfold two
      rw [hw] at hu ⊢
      rw [castHom_comp hU₀ (topObj_castSucc T₀ (q.app (op ⦋a + 1⦌) κ) w) hV₀, Φ.toHom_comp,
        castHom_comp hU (topObj_castSucc T (q.app (op ⦋a + 1⦌) κ) w) hV,
        ← Φ.coneValue_legs κ w _ hu]
      refine congrArg₂ (fun u l => comp (k := k) ((a - t : ℕ) : ℤ) ((t : ℕ) : ℤ) (a : ℤ) (by omega)
        u l) rfl (eq_of_heq ?_)
      rw [← he]
      exact (castHom_heq _ _ _ _).trans ((coneValue_castSucc κ 0 w e).trans
        ((coneValue_castSucc κ 0 w e).symm.trans (castHom_heq _ _ _ _).symm))

end Untwisting

end InfinityCat.DGNerve
